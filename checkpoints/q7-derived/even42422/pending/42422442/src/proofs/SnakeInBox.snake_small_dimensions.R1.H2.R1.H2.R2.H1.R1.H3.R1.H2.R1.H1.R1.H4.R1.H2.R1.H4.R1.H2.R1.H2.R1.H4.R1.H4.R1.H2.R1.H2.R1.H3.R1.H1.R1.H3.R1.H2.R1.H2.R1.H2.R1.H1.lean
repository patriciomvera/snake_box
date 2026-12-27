import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s41939 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 66528440279127) (lf 8781587010278994346006) (lf 155653)) (node (lf 11745468587) (lf 3539321) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 117659421818926) (lf 48933703852103) (lf 48933703852103)) (node (lf 1585320401457348696) (lf 138003206242392) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1140924421) (lf 2056427) (lf 114360350015526) (lf 1140924421)) (node (lf 106114751766697) (lf 14362632278) (lf 106114751766697) (lf 106114751766697)) (node (lf 100344827939109294114897932) (lf 7379508369780556333096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040927463) (lf 16846274670) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161191059) (lf 3260709) (lf 7969930296323065118788) (lf 14161191059)) (node (lf 135801968418967) (lf 963882481382768716) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839151123) (lf 7896107282434980642868) (lf 5839151123) (lf 5839151123)) (node (lf 68727060930637) (lf 8560181037701221892104) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6641602578041397330052) (lf 3539279) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 1144009971319816208) (lf 12953575599) (lf 12953575599)) (node (lf 66526963769417) (lf 1130517864806744072) (lf 66526963769417) (lf 66526963769417)) (node (lf 1657386792662171728) (lf 90169483231246) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 1597579) (lf 136905775440055) (lf 101166882258980) (lf 1597579)) (node (lf 130303739125901) (lf 3539327) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135164195684672269221896) (lf 105565330604086) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892581) (lf 138005085356148) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 14093884496544902529086) (lf 1044942877501489220) (lf 1006739467)) (node (lf 12282388627) (lf 16912449603) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 8265060171711282511912) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 57731139051561) (lf 8781289765007005958152) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14429642899) (lf 3440943) (lf 9003056051943247773766) (lf 14429642899)) (node (lf 136902151184565) (lf 1117024657037197347) (lf 136902151184565) (lf 136902151184565)) (node (lf 16443449541) (lf 8855355989767643299894) (lf 16443449541) (lf 16443449541)) (node (lf 132507057823949) (lf 130851011411976) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96218610196615) (lf 3490139) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575609) (lf 963880277192015888) (lf 12953575609) (lf 12953575609)) (node (lf 778333) (lf 1130517865075179532) (lf 778333) (lf 778333)) (node (lf 1085498367919390896) (lf 792716007721582612) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 10000343173) (lf 66528440393833) (lf 8707755005684329529380) (lf 10000343173)) (node (lf 1433647) (lf 136350381572112) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 139650862661696) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315726437) (lf 972886377069330459) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797121270128132100) (lf 3350935) (lf 14496956504) (lf 9887797121270128132100)) (node (lf 103916265447573) (lf 1144021519011135528) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448841) (lf 9372062974519473537064) (lf 5436448841) (lf 5436448841)) (node (lf 132506789388489) (lf 9076536749378697986056) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 221195) (lf 3473723) (lf 8781713147352444665944) (lf 221195)) (node (lf 1564861) (lf 13690830864) (lf 1564861) (lf 1564861)) (node (lf 65426781003847) (lf 9371954901322555981888) (lf 65426781003847) (lf 65426781003847)) (node (lf 7584211051) (lf 936845488912203788) (lf 7584211051) (lf 7584211051))) (node (node (lf 1333122667058085896) (lf 3211625) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 11953940561512800755778) (lf 1144050653250650128) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1827027) (lf 138001058529300) (lf 1827027) (lf 1827027)) (node (lf 68727329415221) (lf 1044936278552674324) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 4764852231) (lf 136905641107641) (lf 936845490657034278) (lf 4764852231)) (node (lf 131403384971431) (lf 12080930868) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772262603) (lf 136353804124246) (lf 15772262603) (lf 15772262603)) (node (lf 15906676901) (lf 1130533263338471512) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222791) (lf 3211535) (lf 1044949475108126800) (lf 11745222791)) (node (lf 65424633159703) (lf 1116992771199623222) (lf 65424633159703) (lf 65424633159703)) (node (lf 62128917192777) (lf 9371846805035894243374) (lf 62128917192777) (lf 62128917192777)) (node (lf 109412288176133265261412394) (lf 11812274184) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 29140078370853) (lf 3211591) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107765) (lf 783720896249823248) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068487) (lf 9372081008709192351820) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192058031) (lf 8707908114877520871436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 128105521160357) (lf 3539313) (lf 128105521160357) (lf 128105521160357)) (node (lf 6912925767) (lf 98967589650476) (lf 6912925767) (lf 6912925767)) (node (lf 16980353229) (lf 138001058676774) (lf 16980353229) (lf 16980353229)) (node (lf 16980582645) (lf 91269531746326) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 77978150488493595035746308) (lf 65428660084791) (lf 8707908120375079010326) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 3391869) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 138550143057966) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101321433) (lf 138005085290612) (lf 15101321433) (lf 15101321433))) (node (node (lf 4899086345) (lf 14020088513050675347516) (lf 8707908129171172032550) (lf 4899086345)) (node (lf 864788446912544936) (lf 15033720928) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130305886871749) (lf 7896026211044618059816) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577847527) (lf 792710509358055432) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 3211559) (lf 8560262135479863541828) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1117004870861127756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 8855355988668131672116) (lf 1728659) (lf 1728659)) (node (lf 59930162339885) (lf 8707800026287440527368) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 8412526040113556504708) (lf 3162451) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564855) (lf 1080962874132037648) (lf 1564855) (lf 1564855)) (node (lf 12691900407449987498056) (lf 1130534357481406472) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 132507192107217) (lf 101166882078734) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1089541) (lf 135805995245751) (lf 11812503588) (lf 1089541)) (node (lf 103915728511117) (lf 548880) (lf 103915728511117) (lf 103915728511117)) (node (lf 119310502125765) (lf 123157516910646) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876131) (lf 1130512371275055172) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 140204310388927) (lf 1044943977013116998) (lf 13624254603)) (node (lf 1482805) (lf 17047249022) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 9371864816135868874792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66527500509225) (lf 81372987424776) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14429905047) (lf 3375413) (lf 134153707094086) (lf 14429905047)) (node (lf 1116998273120780468) (lf 1144046255204073539) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832672917) (lf 9150593966940080570422) (lf 14832672917) (lf 14832672917)) (node (lf 132507057627309) (lf 792711609138135052) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 127005875364007) (lf 3440993) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953526449) (lf 1135017065582231568) (lf 12953526449) (lf 12953526449)) (node (lf 761883) (lf 9395462156) (lf 761883) (lf 761883)) (node (lf 7986913395) (lf 7969732111551181389844) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074117765) (lf 1693419988264583272) (lf 114360215797796) (lf 11074117765)) (node (lf 11142328850567594852390) (lf 139646432993296) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311039013001) (lf 131954818023496) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852630117) (lf 1130537660177088582) (lf 7852630117) (lf 7852630117))) (node (node (lf 112159649513604) (lf 3514795) (lf 1071986465498316908) (lf 112159649513604)) (node (lf 134702591025301) (lf 1080971124496269356) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223433) (lf 9371846803936382615596) (lf 6510223433) (lf 6510223433)) (node (lf 128108474212521) (lf 7674593206973476683784) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 122058542596238) (lf 3440961) (lf 134154915053656) (lf 122058542596238)) (node (lf 1564851) (lf 16643981328) (lf 1564851) (lf 1564851)) (node (lf 103366625961301253300994070) (lf 9371864833728054919240) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8523751535) (lf 11812306956) (lf 8523751535) (lf 8523751535))) (node (node (lf 92919941079177) (lf 3359083) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940561512599404548) (lf 98967321215016) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 2056403) (lf 138000521674774) (lf 2056403) (lf 2056403)) (node (lf 68727329300533) (lf 114359142055956) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 9597689991) (lf 1121531563521802424) (lf 936849888703545382) (lf 9597689991)) (node (lf 7010555477762724118670) (lf 12214362166) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388921925) (lf 136354475212896) (lf 44535388921925) (lf 44535388921925)) (node (lf 9003074085041038983332) (lf 14496522328) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898505) (lf 3457297) (lf 1062968271664152664) (lf 44531361898505)) (node (lf 11437512780695877238806) (lf 918844288233209928) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 101553901350691461164236816) (lf 9150593962542034059310) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040943819) (lf 972878683709308936) (lf 16040943819) (lf 16040943819))) (node (node (lf 88255274378863047984037892) (lf 3375433) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980123837) (lf 1008900880973791248) (lf 16980123837) (lf 16980123837)) (node (lf 8191327264458147414166) (lf 9298276037806919712880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144046262788374758) (lf 6051198666989325418510) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 128104984289417) (lf 3228021) (lf 128104984289417) (lf 128104984289417)) (node (lf 127007083520135) (lf 112161729380396) (lf 127007083520135) (lf 127007083520135)) (node (lf 778327) (lf 1130522264866586662) (lf 778327) (lf 778327)) (node (lf 16712114357) (lf 11812388886) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 1335429) (lf 113038991888536552793096246) (lf 134150485868566) (lf 1335429)) (node (lf 11068316684945203691532) (lf 3506557) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120437257) (lf 109963242962996) (lf 44535120437257) (lf 44535120437257)) (node (lf 15101272273) (lf 2056368) (lf 15101272273) (lf 15101272273))) (node (node (lf 110512261111943) (lf 1139548161054703836) (lf 108864000622662) (lf 110512261111943)) (node (lf 1080969475564863656) (lf 16107462768) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 114912724033677) (lf 7527172394363048755240) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781927) (lf 8559919828922833928200) (lf 16577781927) (lf 16577781927))) (node (node (lf 12147925139) (lf 3326247) (lf 127556503011396) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 1144026468625399884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564352197) (lf 9298276004821570879540) (lf 14564352197) (lf 14564352197)) (node (lf 110016824868412175078228012) (lf 8707836055084459556872) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 30239724199943) (lf 3473751) (lf 30239724199943) (lf 30239724199943)) (node (lf 2089151) (lf 900819985864507408) (lf 2089151) (lf 2089151)) (node (lf 123709622509769) (lf 16845438984) (lf 123709622509769) (lf 123709622509769)) (node (lf 132507191877809) (lf 12349194254) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 4630585349) (lf 135805189939383) (lf 12349374500) (lf 4630585349)) (node (lf 130304812884133) (lf 100060054863888) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035271) (lf 139650191573046) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892515) (lf 1130531062973005892) (lf 1892515) (lf 1892515))) (node (node (lf 909820592747806859) (lf 1148555359906676926) (lf 1044949474571255888) (lf 909820592747806859)) (node (lf 11363716799950764785700) (lf 900812295390167080) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 7449665551) (lf 9371909852132142661672) (lf 7449665551) (lf 7449665551)) (node (lf 108807751456828358694338600) (lf 7674521149379438624776) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5972877321) (lf 3359031) (lf 118761215164496) (lf 5972877321)) (node (lf 516157) (lf 1144052856904466556) (lf 516157) (lf 516157)) (node (lf 1098999269854691476) (lf 9298276005921082507318) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 139104127393965) (lf 792723703766220812) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 8486322021408760414342) (lf 3539297) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 581699) (lf 1117004865827602448) (lf 581699) (lf 581699)) (node (lf 680011) (lf 138000521609230) (lf 680011) (lf 680011)) (node (lf 16443662515) (lf 8560036929110215540756) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221798021) (lf 136905775554793) (lf 118758262374436) (lf 13221798021)) (node (lf 97318524510375) (lf 13087604776) (lf 97318524510375) (lf 97318524510375)) (node (lf 7969930299079227113608) (lf 117661435084876) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852564517) (lf 1130522267685158992) (lf 7852564517) (lf 7852564517))) (node (node (lf 112161729912964) (lf 3211529) (lf 16510222454) (lf 112161729912964)) (node (lf 6936804533563976614036) (lf 900827139535339566) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223377) (lf 9372026947921477763116) (lf 6510223377) (lf 6510223377)) (node (lf 136904835670185) (lf 91268592222216) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 303139) (lf 3547567) (lf 134155988795496) (lf 303139)) (node (lf 2056371) (lf 810740295393411088) (lf 2056371) (lf 2056371)) (node (lf 103367511432038389123694614) (lf 8855446071655795523656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7449960495) (lf 107761535320076) (lf 7449960495) (lf 7449960495))) (node (node (lf 128104984289447) (lf 3244397) (lf 128104984289447) (lf 128104984289447)) (node (lf 15369576645) (lf 112161460944936) (lf 15369576645) (lf 15369576645)) (node (lf 6510321741) (lf 1130534358420930582) (lf 6510321741) (lf 6510321741)) (node (lf 13724936101522781798452) (lf 127553281785876) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 10134610055) (lf 2056315) (lf 7305793449980110340134) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 13087801408) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 138554572243056) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274567) (lf 1130537662458789992) (lf 7047274567) (lf 7047274567))) (node (node (lf 1225023080250851340) (lf 3277077) (lf 15570763880) (lf 1225023080250851340)) (node (lf 135802102669491) (lf 963880284506996808) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353737) (lf 9298239972726016966702) (lf 132506252353737) (lf 132506252353737)) (node (lf 1941613) (lf 7305793433487435923464) (lf 1941613) (lf 1941613))) (node (node (lf 95119098552453) (lf 3391821) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 810743593928343568) (lf 1564735) (lf 1564735)) (node (lf 9076798001593970114710) (lf 1130484879457419272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144045712696983726) (lf 828752500919402510) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8560081976655523119240) (lf 3277175) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1035937878814244998) (lf 136350985551916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114603743) (lf 1130537658029604902) (lf 17114603743) (lf 17114603743)) (node (lf 16443547829) (lf 1107986673470193686) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1335431) (lf 140204444672231) (lf 7305658340891777351716) (lf 1335431)) (node (lf 97318390292621) (lf 3408255) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333810761) (lf 131953475846196) (lf 57730333810761) (lf 57730333810761)) (node (lf 942187) (lf 138003206307928) (lf 942187) (lf 942187))) (node (node (lf 900812293645844612) (lf 9335178535360133824700) (lf 129754721550444) (lf 900812293645844612)) (node (lf 7717969971) (lf 16643981379) (lf 7717969971) (lf 7717969971)) (node (lf 130306960629957) (lf 9150485872852442087464) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642343) (lf 792711608869699592) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3691175955) (lf 3457325) (lf 8707800060372300988486) (lf 3691175955)) (node (lf 106115288719529) (lf 1117010363385823299) (lf 106115288719529) (lf 106115288719529)) (node (lf 14161584277) (lf 7896107283534492270646) (lf 14161584277) (lf 14161584277)) (node (lf 139104127639757) (lf 127552476479496) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 88859811084653856798556166) (lf 3277145) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223028284) (lf 1135007169977434128) (lf 175926223028284) (lf 175926223028284)) (node (lf 16711950553) (lf 138000521592844) (lf 16711950553) (lf 16711950553)) (node (lf 132506789224625) (lf 118756785979406) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 2483200005) (lf 9150697582724241866934) (lf 8781532974780047196196) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 112163272884240) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147913) (lf 123158187999296) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990851) (lf 1130538759554515012) (lf 1990851) (lf 1990851))) (node (node (lf 42332338626565) (lf 3195139) (lf 1107999869354557520) (lf 42332338626565)) (node (lf 134702591025331) (lf 963877533915988008) (lf 134702591025331) (lf 134702591025331)) (node (lf 12322920488879407054862) (lf 9371954888128416448552) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 136904835915977) (lf 792723703497785352) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 153937533648916) (lf 3506487) (lf 130855843250256) (lf 153937533648916)) (node (lf 516139) (lf 12080021520) (lf 516139) (lf 516139)) (node (lf 1761367) (lf 7896125303430559924288) (lf 1761367) (lf 1761367)) (node (lf 9298240007368015970476) (lf 792724803277864972) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 57727112241189) (lf 3260771) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 1080987063388209168) (lf 1630403) (lf 1630403)) (node (lf 1827037) (lf 1130537656418992142) (lf 1827037) (lf 1827037)) (node (lf 9224480056519836713138) (lf 972874286468104212) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2617319431) (lf 136905775456441) (lf 127554355527716) (lf 2617319431)) (node (lf 97318524477583) (lf 13087637548) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443753096) (lf 138552156323916) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241477) (lf 1130537660848177232) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154255887) (lf 3178765) (lf 936857586492899398) (lf 3154255887)) (node (lf 9002857884217955877012) (lf 1144021519816441908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 44535388905489) (lf 8264961095818015064110) (lf 44535388905489) (lf 44535388905489)) (node (lf 9150634525732254580904) (lf 936845488643768328) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1368227) (lf 3260741) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 1080956277062172688) (lf 4362575925) (lf 4362575925)) (node (lf 119311441649815) (lf 9372081006510169096264) (lf 119311441649815) (lf 119311441649815)) (node (lf 110621361578709332567834670) (lf 8707800028486463782924) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 101716705222821) (lf 3375473) (lf 101716705222821) (lf 101716705222821)) (node (lf 15369543813) (lf 136350717116456) (lf 15369543813) (lf 15369543813)) (node (lf 15101305037) (lf 1130512369127571492) (lf 15101305037) (lf 15101305037)) (node (lf 16980549875) (lf 90170020102166) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 13355901063) (lf 1007723) (lf 7674737338654227218470) (lf 13355901063)) (node (lf 132503030849709) (lf 13691543628) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344827939109294114947140) (lf 139654889193596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927719) (lf 1130537662727225452) (lf 7449927719) (lf 7449927719))) (node (node (lf 5570224147) (lf 3522841) (lf 7674737355146901635140) (lf 5570224147)) (node (lf 101717107859607) (lf 1117002671837872200) (lf 101717107859607) (lf 101717107859607)) (node (lf 131956429430984) (lf 9297978767246163886132) (lf 131956429430984) (lf 131956429430984)) (node (lf 68726792478765) (lf 8707745983091911983112) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99517413499013) (lf 3359055) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 1008901980485435408) (lf 4228309039) (lf 4228309039)) (node (lf 6510288983) (lf 138000521560072) (lf 6510288983) (lf 6510288983)) (node (lf 62129856913489) (lf 8560027918612425900046) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1400875) (lf 3424633) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 100067235512366) (lf 44535120453701) (lf 44535120453701)) (node (lf 2089183) (lf 16845832368) (lf 2089183) (lf 2089183)) (node (lf 66528440377431) (lf 8560172038198548529174) (lf 66528440377431) (lf 66528440377431)))))) (node (node (node (node (node (lf 286725) (lf 66528440148023) (lf 114359276273686) (lf 286725)) (node (lf 11611234443) (lf 3187075) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 123156980039726) (lf 57729796874311) (lf 57729796874311)) (node (lf 1585320401457348688) (lf 138004279984232) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 4899020805) (lf 2072701) (lf 8560262118987189125158) (lf 4899020805)) (node (lf 132503030833321) (lf 14362001475) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912724082885) (lf 9297969753449839362088) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577798375) (lf 1130538762775740532) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 3309861) (lf 8560226106682844512324) (lf 12013723795)) (node (lf 135802505322647) (lf 963882476215304259) (lf 135802505322647) (lf 135802505322647)) (node (lf 12470512451469747699730) (lf 8855337974269622157364) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727060930605) (lf 108860778528776) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 8412526040113757855906) (lf 3211601) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581247) (lf 864790088797028368) (lf 1581247) (lf 1581247)) (node (lf 6510288969) (lf 1130522262853320712) (lf 6510288969) (lf 6510288969)) (node (lf 1657386792662138960) (lf 792724803412082702) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 1335443) (lf 136905775308983) (lf 891809494249029668) (lf 1335443)) (node (lf 103915728511141) (lf 1335363) (lf 103915728511141) (lf 103915728511141)) (node (lf 99135754527527676485877768) (lf 109963377180726) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925349) (lf 1507355) (lf 1925349) (lf 1925349))) (node (node (lf 80396297311661228071944203) (lf 14093884496544902398014) (lf 13154779204) (lf 80396297311661228071944203)) (node (lf 16308953267) (lf 16913031292) (lf 16308953267) (lf 16308953267)) (node (lf 8707800064226900869260) (lf 8855355982071061905448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528037642313) (lf 792714907404632072) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118209782145171) (lf 3457327) (lf 127556637229126) (lf 118209782145171)) (node (lf 136901614280873) (lf 1117024659922944112) (lf 136901614280873) (lf 136901614280873)) (node (lf 14564237461) (lf 9150548930943806783542) (lf 14564237461) (lf 14564237461)) (node (lf 132507057823917) (lf 134149546344456) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 127005338443943) (lf 3318163) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575601) (lf 1008916274136809488) (lf 12953575601) (lf 12953575601)) (node (lf 761939) (lf 1130531059214909452) (lf 761939) (lf 761939)) (node (lf 1085498367650955440) (lf 8559964871516177481748) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 11074084997) (lf 66528440393817) (lf 8781541981979301953572) (lf 11074084997)) (node (lf 61026049810471) (lf 136347495456784) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502109321) (lf 112163608428616) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852597349) (lf 1130522267014070342) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 3416479) (lf 1062977067220303976) (lf 112711552835723)) (node (lf 134702859493557) (lf 900827139401121836) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223437) (lf 9372080988917983051816) (lf 6510223437) (lf 6510223437)) (node (lf 132506789388457) (lf 90169080578056) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1237135) (lf 3350935) (lf 9003074076237361938520) (lf 1237135)) (node (lf 1548467) (lf 14362001424) (lf 1548467) (lf 1548467)) (node (lf 65426781003799) (lf 7896125307828606435400) (lf 65426781003799) (lf 65426781003799)) (node (lf 62129856929839) (lf 972874285931233292) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1333122667058069512) (lf 3228009) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 11953832472922519257092) (lf 1144052852273938448) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1827019) (lf 1130512368053829652) (lf 1827019) (lf 1827019)) (node (lf 68727597867109) (lf 12349243412) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 2617434119) (lf 136904835801273) (lf 972874287676063782) (lf 2617434119)) (node (lf 131403384971407) (lf 12080144436) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980235) (lf 138552827412566) (lf 13758980235) (lf 13758980235)) (node (lf 16443547845) (lf 1130534362850115672) (lf 16443547845) (lf 16443547845))) (node (node (lf 95667109314694) (lf 3244303) (lf 1062963873617641552) (lf 95667109314694)) (node (lf 11437260579116744491030) (lf 1144014369366499382) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53331750363153) (lf 8265105211006091182126) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040960235) (lf 882806691161735176) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139809902597) (lf 3260743) (lf 29139809902597) (lf 29139809902597)) (node (lf 8389107757) (lf 819749693805658128) (lf 8389107757) (lf 8389107757)) (node (lf 122609976533143) (lf 9371954913417183887446) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203907735727) (lf 127552744914956) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 128104447385737) (lf 3424627) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821732469624815622) (lf 100067101294636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338135) (lf 1130511269750145062) (lf 6510338135) (lf 6510338135)) (node (lf 139104933028021) (lf 101166882144278) (lf 139104933028021) (lf 139104933028021))))) (node (node (node (node (lf 1106053) (lf 69826975162455) (lf 127553416003606) (lf 1106053)) (node (lf 8633859947400709554314) (lf 3416479) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 139649654702126) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101321425) (lf 138005219508342) (lf 15101321425) (lf 15101321425))) (node (node (lf 40134926016521) (lf 14020088513050675216444) (lf 9076843010646034153510) (lf 40134926016521)) (node (lf 1080961229026328744) (lf 15033172035) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 112713566560397) (lf 8264961092519480180776) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911047) (lf 7231754255613330292744) (lf 16040911047) (lf 16040911047))) (node (node (lf 3556941843) (lf 3227943) (lf 8707836088069808390212) (lf 3556941843)) (node (lf 9076653869361651925142) (lf 1135019269370642508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309215443) (lf 8855446060660679245876) (lf 16309215443) (lf 16309215443)) (node (lf 68726792233005) (lf 9076734907762302648328) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1368103) (lf 3359063) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 1116991671687872528) (lf 17114325175) (lf 17114325175)) (node (lf 15101272279) (lf 1130537656016338952) (lf 15101272279) (lf 15101272279)) (node (lf 132507192107185) (lf 936845489046421518) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 872488965) (lf 140204310323415) (lf 891813892295540772) (lf 872488965)) (node (lf 130304812916909) (lf 1597456) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595147973) (lf 131953610063926) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925351) (lf 1130517868833275972) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 1148555360443678942) (lf 1062958375522631750) (lf 11476787339)) (node (lf 29140480991253) (lf 878296496611885096) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449747527) (lf 8265105207707556298792) (lf 7449747527) (lf 7449747527)) (node (lf 108807751488355205487820872) (lf 6051207670890045292552) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 963870385950048390) (lf 3391797) (lf 135253218738246) (lf 963870385950048390)) (node (lf 1116994424628740264) (lf 1144046259834699888) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16443285653) (lf 9298167919530025418806) (lf 16443285653) (lf 16443285653)) (node (lf 139104127590605) (lf 7969633027961332547596) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6715398561535624495238) (lf 3473761) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 869299194305118384) (lf 1144024264971190288) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 778323) (lf 16845471756) (lf 778323) (lf 778323)) (node (lf 111830139851395719213236274) (lf 8781388850795878055956) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 13221601413) (lf 1693419988264583256) (lf 8560262117887677497380) (lf 13221601413)) (node (lf 11142328842320922066958) (lf 11274616867) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035209) (lf 136352864600136) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693637) (lf 1130538759688732742) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891447050372) (lf 3547567) (lf 15839133804) (lf 918828891447050372)) (node (lf 103915996881045) (lf 1116987276527599660) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583965257) (lf 8265060173910305767468) (lf 7583965257) (lf 7583965257)) (node (lf 136905372803273) (lf 7969741112153366380552) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1843393) (lf 3473729) (lf 135254426697816) (lf 1843393)) (node (lf 1564843) (lf 16912449552) (lf 1564843) (lf 1564843)) (node (lf 103367511432038939215151126) (lf 8855401035659521736776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826572574767) (lf 936849886958714892) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 128104447402149) (lf 3539307) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758963909) (lf 100066832859176) (lf 13758963909) (lf 13758963909)) (node (lf 2056395) (lf 1130511268676403222) (lf 2056395) (lf 2056395)) (node (lf 13724936103172250681444) (lf 8707836061681529323540) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 10134560903) (lf 9187586568371679461560) (lf 972878685722574886) (lf 10134560903)) (node (lf 8781505959783715651750) (lf 13087719478) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551710789) (lf 138553498501216) (lf 59928551710789) (lf 59928551710789)) (node (lf 1892455) (lf 16846094424) (lf 1892455) (lf 1892455))) (node (node (lf 44531361882121) (lf 3490065) (lf 1108004267937939544) (lf 44531361882121)) (node (lf 11437512784544503480342) (lf 963880277192015907) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709085556937) (lf 9298167915131978907694) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943787) (lf 1044936277747367944) (lf 16040943787) (lf 16040943787))) (node (node (lf 88255274414891845003001860) (lf 3457353) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 1080958476085461008) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061571222) (lf 2056219) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1080995317913796782) (lf 6051207674188580175886) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 128105521160329) (lf 3277173) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023044231) (lf 117659287601196) (lf 127008023044231) (lf 127008023044231)) (node (lf 8523604055) (lf 1130531060959739942) (lf 8523604055) (lf 8523604055)) (node (lf 16980549861) (lf 891813891356016662) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1597573) (lf 140204444672243) (lf 135249997512726) (lf 1597573)) (node (lf 11068532865973856059428) (lf 3539325) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333745221) (lf 112162266251316) (lf 57730333745221) (lf 57730333745221)) (node (lf 1013431976714764496) (lf 138001864130628) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110512261111941) (lf 1139548161054703804) (lf 114361558761552) (lf 110512261111941)) (node (lf 1466419) (lf 16107044931) (lf 1466419) (lf 1466419)) (node (lf 130306960662733) (lf 7896107275837910876200) (lf 130306960662733) (lf 130306960662733)) (node (lf 15503777959) (lf 76974940848136) (lf 15503777959) (lf 15503777959))) (node (node (lf 12147925125) (lf 3457321) (lf 129755526299716) (lf 12147925125)) (node (lf 106115288719541) (lf 1080981565829988419) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443449555) (lf 9372080995515052818484) (lf 16443449555) (lf 16443449555)) (node (lf 139104396091627) (lf 118756383326216) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 56628540203047) (lf 3490135) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581121) (lf 918834384642424848) (lf 1581121) (lf 1581121)) (node (lf 136904298930391) (lf 1130481581190922252) (lf 136904298930391) (lf 136904298930391)) (node (lf 132507057856721) (lf 108861181181966) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1409392645) (lf 9372063017957968363734) (lf 7305793448880598712356) (lf 1409392645)) (node (lf 130303739076749) (lf 109955995164688) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 109964048269376) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990891) (lf 1130533261996294212) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 9408965512754617893054) (lf 1062963873080770640) (lf 1155085)) (node (lf 11363716799950764785684) (lf 900827139132686376) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12322920488879407054918) (lf 8855446054063609479208) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 136905372803303) (lf 8559964864919107715080) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5972860937) (lf 3408183) (lf 8707908152260916215888) (lf 5972860937)) (node (lf 499763) (lf 11274616848) (lf 499763) (lf 499763)) (node (lf 1098997070428668052) (lf 9372080996614564446262) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9298240007368016167116) (lf 7305649320498383061004) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 8486322024707295297670) (lf 3162467) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 1135019264605519888) (lf 614467) (lf 614467)) (node (lf 679963) (lf 1130511268139532302) (lf 679963) (lf 679963)) (node (lf 16577880275) (lf 101166882127892) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 7231862348606289805445) (lf 136905775554777) (lf 8707908128071660404772) (lf 7231862348606289805445)) (node (lf 97318524510351) (lf 11543085091) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560226109437932765320) (lf 123158993305676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6778560549) (lf 1130531063778312272) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3293449) (lf 936856486981271620) (lf 1171471)) (node (lf 9002857885867424759972) (lf 900827139937992756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965201) (lf 8264952088618760306734) (lf 7583965201) (lf 7583965201)) (node (lf 9150666052579048063176) (lf 101166882029576) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 319523) (lf 3178821) (lf 135255500439656) (lf 319523)) (node (lf 2056363) (lf 819747494782369808) (lf 2056363) (lf 2056363)) (node (lf 119311441748119) (lf 9150666034429723279432) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523735143) (lf 8560181039900245147660) (lf 8523735143) (lf 8523735143))) (node (node (lf 101716168335497) (lf 3260781) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490495621) (lf 117659019165736) (lf 13490495621) (lf 13490495621)) (node (lf 8389402717) (lf 1130537656955863062) (lf 8389402717) (lf 8389402717)) (node (lf 13724936103172250566708) (lf 6125057705276382412822) (lf 13724936103172250566708) (lf 13724936103172250566708)))) (node (node (node (lf 11208351879) (lf 1024123) (lf 7674728331454972461094) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 13423108168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 139654083887216) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274535) (lf 1130538761970434152) (lf 7047274535) (lf 7047274535))) (node (node (lf 1225023080250851336) (lf 3375385) (lf 15839199340) (lf 1225023080250851336)) (node (lf 105015777091751) (lf 1080973869248479267) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159329734856) (lf 9298276001523035996206) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727060930667) (lf 7674728314962298044424) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 125905692598437) (lf 3457357) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592311) (lf 819750793317302288) (lf 4362592311) (lf 4362592311)) (node (lf 1777753) (lf 1130485978969063432) (lf 1777753) (lf 1777753)) (node (lf 1974385) (lf 7231862345302922264590) (lf 1974385) (lf 1974385))) (node (node (lf 8560118005452542083208) (lf 3342711) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486466154191170060422) (lf 138550008840236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1843423) (lf 1130538757541249062) (lf 1843423) (lf 1843423)) (node (lf 9298276040563618513076) (lf 12349259798) (lf 9298276040563618513076) (lf 9298276040563618513076))))) (node (node (node (node (lf 1597575) (lf 140204444672215) (lf 7969741127546529169444) (lf 1597575)) (node (lf 130304007577771) (lf 3441023) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933703852041) (lf 136351522422836) (lf 48933703852041) (lf 48933703852041)) (node (lf 876611) (lf 138004280049768) (lf 876611) (lf 876611))) (node (node (lf 900812293645844612) (lf 2089087) (lf 1507504) (lf 900812293645844612)) (node (lf 12282405043) (lf 16644595832) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 9298059825442386935848) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642341) (lf 828740405888663560) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5838659603) (lf 3506477) (lf 114362497499206) (lf 5838659603)) (node (lf 136902151184567) (lf 1117010368419266646) (lf 136902151184567) (lf 136902151184567)) (node (lf 16443400341) (lf 8855337975369133785142) (lf 16443400341) (lf 16443400341)) (node (lf 139104127639725) (lf 8781713103371979554824) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88859811120682653817520134) (lf 3359067) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028284) (lf 1144014369366392848) (lf 175926223028284) (lf 175926223028284)) (node (lf 16711885001) (lf 138001058463756) (lf 16711885001) (lf 16711885001)) (node (lf 1085498367919587536) (lf 8707908115977032499214) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 4630683653) (lf 9372063017957162926262) (lf 107763145932836) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 117653516083216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311039013061) (lf 131954281152576) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990819) (lf 13153894427) (lf 1990819) (lf 1990819))) (node (node (lf 42334217707533) (lf 3219847) (lf 13960085584) (lf 42334217707533)) (node (lf 99517816152213) (lf 1008913530189774888) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920488879407022094) (lf 9150666016837537234984) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 136904835915945) (lf 828752500516749320) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 153937533648904) (lf 3522871) (lf 135253889826896) (lf 153937533648904)) (node (lf 516123) (lf 12214255632) (lf 516123) (lf 516123)) (node (lf 65426915254343) (lf 8855355995265201438784) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298226494919463764140) (lf 8707610877302113878028) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 57727112241161) (lf 3309923) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 1135030259721961488) (lf 1663171) (lf 1663171)) (node (lf 1810643) (lf 16845488142) (lf 1810643) (lf 1810643)) (node (lf 2007157) (lf 1044931880506163220) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764803079) (lf 136905775325369) (lf 9076870031144286797860) (lf 4764803079)) (node (lf 131403519221927) (lf 11678277678) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 139651667968076) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 1130538760359821392) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154239499) (lf 3195149) (lf 972886383511928902) (lf 3154239499)) (node (lf 9002857885867424645268) (lf 900819985864613942) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192781) (lf 9371765740242601426990) (lf 62128917192781) (lf 62128917192781)) (node (lf 9150666052579047833768) (lf 972874285662797832) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1400995) (lf 3293509) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 1116985074618007568) (lf 4362575917) (lf 4362575917)) (node (lf 135804250415255) (lf 8855401037858544992332) (lf 135804250415255) (lf 135804250415255)) (node (lf 140203907735787) (lf 114358605185036) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 97318121808009) (lf 3408241) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412634141899923931268) (lf 138549740404776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980386013) (lf 16845668388) (lf 16980386013) (lf 16980386013)) (node (lf 139104664576181) (lf 7231871356900223533078) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13356032135) (lf 2072827) (lf 7969885243834116915238) (lf 13356032135)) (node (lf 106114751783081) (lf 13690830915) (lf 106114751783081) (lf 106114751783081)) (node (lf 100344237589254090412032012) (lf 7379472340983537303592) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986798663) (lf 16846258284) (lf 7986798663) (lf 7986798663))) (node (node (lf 82814444134824463330082835) (lf 3178789) (lf 7969885260326791331908) (lf 82814444134824463330082835)) (node (lf 135802102669479) (lf 1135017070347386952) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080987069898653896) (lf 7379562419573154644020) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 59930564993069) (lf 107761266884616) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 125906229502117) (lf 3408207) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 1080959575597105168) (lf 8523341879) (lf 8523341879)) (node (lf 66526426882121) (lf 138001058430984) (lf 66526426882121) (lf 66526426882121)) (node (lf 62129722695761) (lf 8781388847497343172622) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154485291) (lf 3449251) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 105564793733166) (lf 48933166964805) (lf 48933166964805)) (node (lf 1843297) (lf 138001864065092) (lf 1843297) (lf 1843297)) (node (lf 66528440377399) (lf 107762206408726) (lf 66528440377399) (lf 66528440377399)))))) (node (node (node (node (node (lf 548871) (lf 69826975260759) (lf 8707836062781040951318) (lf 548871)) (node (lf 15772000427) (lf 3219847) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 131953073193006) (lf 44535120453641) (lf 44535120453641)) (node (lf 1585320401457315920) (lf 138004548419692) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 40134925950981) (lf 68727329366109) (lf 8707836071577133973542) (lf 40134925950981)) (node (lf 132504104607917) (lf 14362894422) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306155323595) (lf 9371756729744811786280) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257863) (lf 16846323828) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 3326245) (lf 8707800059272789360708) (lf 14161207443)) (node (lf 135801968320663) (lf 1080976073842098252) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761491) (lf 9298059832039456702516) (lf 1761491) (lf 1761491)) (node (lf 62129722466349) (lf 7969930263337716285448) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 8412490009117514285188) (lf 3244369) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114341567) (lf 900818886352863248) (lf 17114341567) (lf 17114341567)) (node (lf 8120967257) (lf 1130531058946473992) (lf 8120967257) (lf 8120967257)) (node (lf 1657386792527921232) (lf 828753600431046670) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 1597587) (lf 140204310421719) (lf 972874287541846052) (lf 1597587)) (node (lf 97318390243469) (lf 131954482479139) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485861384) (lf 112162400469046) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990885) (lf 1507451) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 14093884496544365527102) (lf 936857585956028486) (lf 9597722763)) (node (lf 16308920467) (lf 17046986878) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132620) (lf 9150503887250951602216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642281) (lf 7674512142180183867400) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12282159239) (lf 3506479) (lf 129755660517446) (lf 12282159239)) (node (lf 136902151184553) (lf 1117024662070427760) (lf 136902151184553) (lf 136902151184553)) (node (lf 16443449493) (lf 9371909859828724056118) (lf 16443449493) (lf 16443449493)) (node (lf 139104396091597) (lf 135249057988616) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100616656707719) (lf 3375457) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559225) (lf 1080973869248479248) (lf 12953559225) (lf 12953559225)) (node (lf 761931) (lf 1130533258238197772) (lf 761931) (lf 761931)) (node (lf 1085497268139327664) (lf 82473304375316) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 13221568645) (lf 66528440295513) (lf 9076689887159191650340) (lf 13221568645)) (node (lf 61026049777679) (lf 138546786885648) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 117661166649416) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258181) (lf 1130531063107223622) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 3449251) (lf 1071984266475061352) (lf 112711552835717)) (node (lf 101716973625493) (lf 918841537910636588) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965261) (lf 9371729710346070769708) (lf 7583965261) (lf 7583965261)) (node (lf 136904835899593) (lf 792724803009429512) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1564823) (lf 3375425) (lf 129756868477016) (lf 1564823)) (node (lf 1548459) (lf 15033171984) (lf 1548459) (lf 1548459)) (node (lf 65426780905495) (lf 8855355999663247949896) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826572574823) (lf 1062946278478807052) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 97318121824421) (lf 3309929) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681079912863791333380) (lf 94569274638376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056415) (lf 1130533258775068692) (lf 2056415) (lf 2056415)) (node (lf 68727597867061) (lf 8560181044298291658772) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 4764917767) (lf 1121531563521933528) (lf 1044931881714122790) (lf 4764917767)) (node (lf 131404458746023) (lf 13087703092) (lf 131404458746023) (lf 131404458746023)) (node (lf 1053954476615417994) (lf 139652339056726) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443547813) (lf 1130537661385048152) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3375377) (lf 1071971072872398928) (lf 9346855575561)) (node (lf 11437512784544503578662) (lf 918839888039215168) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 62127843385361) (lf 9150548926545760272430) (lf 62127843385361) (lf 62127843385361)) (node (lf 15906726091) (lf 891813890416492552) (lf 15906726091) (lf 15906726091))) (node (node (lf 29140078338053) (lf 3293511) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559221) (lf 900814488306286608) (lf 12953559221) (lf 12953559221)) (node (lf 135804116066455) (lf 9298239994716249522262) (lf 135804116066455) (lf 135804116066455)) (node (lf 140203773485231) (lf 129751768203276) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101716705222793) (lf 3178869) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023060679) (lf 105564659515436) (lf 127008023060679) (lf 127008023060679)) (node (lf 794719) (lf 1130512369261789222) (lf 794719) (lf 794719)) (node (lf 16712114405) (lf 936845489583292438) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 1138821) (lf 69826975162423) (lf 129752439291926) (lf 1138821)) (node (lf 1417261) (lf 3441021) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 100067638165556) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101305049) (lf 1441819) (lf 15101305049) (lf 15101305049))) (node (node (lf 4899282953) (lf 14020088513050138345532) (lf 127554489745446) (lf 4899282953)) (node (lf 1080969475564880044) (lf 15033983072) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510062301381) (lf 9297978760649094119464) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911015) (lf 7305541231908302716936) (lf 16040911015) (lf 16040911015))) (node (node (lf 3556941829) (lf 3260711) (lf 118760409858116) (lf 3556941829)) (node (lf 9076626847213796245654) (lf 1144026466477916236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134419) (lf 9298239976024551850036) (lf 14430134419) (lf 14430134419)) (node (lf 110016824881924623630630988) (lf 114358336749576) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 30239724216359) (lf 3408215) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564847) (lf 1135006070465789968) (lf 1564847) (lf 1564847)) (node (lf 14564384969) (lf 1130538755527983112) (lf 14564384969) (lf 14564384969)) (node (lf 132507192074449) (lf 1044931880103510030) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1409359877) (lf 140204310323383) (lf 972878685588357156) (lf 1409359877)) (node (lf 130304007577741) (lf 107213658325008) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 136351656640566) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990887) (lf 972885277557686299) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 1148555360443678910) (lf 13288996934) (lf 13624270987)) (node (lf 64324987412517) (lf 878300894658461736) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436399631) (lf 8855401018067335692328) (lf 5436399631) (lf 5436399631)) (node (lf 108807751488355205487820840) (lf 6124994647185017716744) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1543675913) (lf 3424565) (lf 8560262142076933308496) (lf 1543675913)) (node (lf 1116998273120780456) (lf 1135043456478969976) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1098999269854691524) (lf 9371954895824997842998) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 139104127590573) (lf 792716007184711692) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8486322024707362447522) (lf 3490145) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1597507) (lf 1008918473160097808) (lf 1597507) (lf 1597507)) (node (lf 778315) (lf 1130493675953225742) (lf 778315) (lf 778315)) (node (lf 16577896691) (lf 792724803814735892) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074183301) (lf 1693419988264484952) (lf 8781623046772594769956) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 11275624488) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107668906121) (lf 138551887888456) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693605) (lf 13288128539) (lf 7315693605) (lf 7315693605))) (node (node (lf 112161729912970) (lf 3383707) (lf 15973351534) (lf 112161729912970)) (node (lf 134702859460757) (lf 1135014320024813612) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436416017) (lf 9298077842039919706156) (lf 5436416017) (lf 5436416017)) (node (lf 136905372803241) (lf 8707610875103090622472) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1835200) (lf 3506497) (lf 8781713156148537688168) (lf 1835200)) (node (lf 2056383) (lf 17046683664) (lf 2056383) (lf 2056383)) (node (lf 103367511405016791359471638) (lf 9150548940839411433544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584210991) (lf 12349177868) (lf 7584210991) (lf 7584210991))) (node (node (lf 101716705222823) (lf 3178861) (lf 101716705222823) (lf 101716705222823)) (node (lf 125907840344261) (lf 105564391079976) (lf 125907840344261) (lf 125907840344261)) (node (lf 1126021967398977738) (lf 1130522263792844822) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 13724936103172250681396) (lf 118757188632596) (lf 13724936103172250681396) (lf 13724936103172250681396)))) (node (node (node (lf 11208302727) (lf 1121531562716496056) (lf 1062950678270148646) (lf 11208302727)) (node (lf 8781442908838841073806) (lf 12886237248) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132727140421) (lf 139653010145376) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449944167) (lf 1130533264412213352) (lf 7449944167) (lf 7449944167))) (node (node (lf 1224988445433233416) (lf 3522833) (lf 14497022040) (lf 1224988445433233416)) (node (lf 93696104730988573316399126) (lf 963880282359513160) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 132505178579145) (lf 9371954891426951331886) (lf 132505178579145) (lf 132505178579145)) (node (lf 15772246187) (lf 1062950676256882696) (lf 15772246187) (lf 15772246187))) (node (node (lf 88255274414894044026257412) (lf 3490121) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091061) (lf 1135001672419213328) (lf 16980091061) (lf 16980091061)) (node (lf 9076770979996205891734) (lf 1130480481410842632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144046262788374702) (lf 82472901722126) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 6789194545579406164104) (lf 3309941) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1035945575462789314) (lf 123156845821996) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1040479) (lf 1130533259983028262) (lf 1040479) (lf 1040479)) (node (lf 139104664461493) (lf 936849887629803542) (lf 139104664461493) (lf 139104664461493))))) (node (node (node (node (lf 1138823) (lf 136905775538391) (lf 792724804888477732) (lf 1138823)) (node (lf 11068532865973856059404) (lf 3359103) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166948361) (lf 117659824472116) (lf 48933166948361) (lf 48933166948361)) (node (lf 942181) (lf 138001998348358) (lf 942181) (lf 942181))) (node (node (lf 92368171745412) (lf 1139548161054572732) (lf 118759605272664) (lf 92368171745412)) (node (lf 3691421747) (lf 16107724912) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301325) (lf 8265042157312772997160) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870068535266164902) (lf 6051171642093026263048) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 98966046916740) (lf 3375405) (lf 7969930297422576746566) (lf 98966046916740)) (node (lf 101717107974313) (lf 1080981571400237142) (lf 101717107974313) (lf 101717107974313)) (node (lf 14564352149) (lf 7527136373262611120182) (lf 14564352149) (lf 14564352149)) (node (lf 132507057873101) (lf 8707908112678497615880) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 88858040197222780681601030) (lf 3539287) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175926223028284) (lf 1080963973643681808) (lf 175926223028284) (lf 175926223028284)) (node (lf 136903762043081) (lf 1130484879725854732) (lf 136903762043081) (lf 136903762043081)) (node (lf 132507057856689) (lf 114358739402766) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2483134469) (lf 9372063017957968363702) (lf 7969876235535350530084) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 109964249595920) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906183) (lf 112163071557696) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925315) (lf 1130534361507938372) (lf 1925315) (lf 1925315))) (node (node (lf 42332338626571) (lf 3162371) (lf 1071971072335528016) (lf 42332338626571)) (node (lf 101716973740197) (lf 918826688060915747) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322848423588385046542) (lf 9150593959243499175976) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 132506789404873) (lf 8707538817509052563464) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 153933104447496) (lf 3424567) (lf 127557308317776) (lf 153933104447496)) (node (lf 499755) (lf 11543085072) (lf 499755) (lf 499755)) (node (lf 1098999269451923604) (lf 7527172407557188288576) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9298240007368016167084) (lf 7969732107153134878732) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1384489) (lf 3195235) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 1144026463994478608) (lf 680003) (lf 680003)) (node (lf 614427) (lf 1130531059349127182) (lf 614427) (lf 614427)) (node (lf 16577880243) (lf 882802293920530452) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1105927) (lf 136905775554745) (lf 8781695104366632828964) (lf 1105927)) (node (lf 131403519221931) (lf 11544059948) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262138234951729288) (lf 131955086458956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906709733) (lf 1130533262801600592) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140973579) (lf 3326217) (lf 1044942878038360132) (lf 1140973579)) (node (lf 9002857885867424759956) (lf 963877534721294388) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 9150395804158429397038) (lf 53331750395977) (lf 53331750395977)) (node (lf 9150666052579048063144) (lf 882802293115224072) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 417827) (lf 3195205) (lf 130857722298476) (lf 417827)) (node (lf 1126004373065187498) (lf 918826688060915728) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 122610110881943) (lf 9298239987019668127816) (lf 122610110881943) (lf 122610110881943)) (node (lf 7449927727) (lf 108861046964236) (lf 7449927727) (lf 7449927727))) (node (node (lf 128105521160359) (lf 3162479) (lf 128105521160359) (lf 128105521160359)) (node (lf 15369609413) (lf 123156577386536) (lf 15369609413) (lf 15369609413)) (node (lf 8389369933) (lf 16845553686) (lf 8389369933) (lf 8389369933)) (node (lf 139104933028083) (lf 7305649325995941199894) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 13355835527) (lf 1040507) (lf 8560172046994641551398) (lf 13355835527)) (node (lf 97318524526761) (lf 13422362691) (lf 97318524526761) (lf 97318524526761)) (node (lf 59929625468997) (lf 138555109113976) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986864231) (lf 16846225512) (lf 7986864231) (lf 7986864231))) (node (node (lf 1225023080250834952) (lf 3424537) (lf 15973417070) (lf 1225023080250834952)) (node (lf 105015777091735) (lf 1080973874818842696) (lf 105015777091735) (lf 105015777091735)) (node (lf 131955422757064) (lf 9372062977818008420398) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129722712141) (lf 7969876220142187741192) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 99517145063557) (lf 3490125) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592303) (lf 900815587817930768) (lf 4362592303) (lf 4362592303)) (node (lf 53332287348809) (lf 1130493675550572552) (lf 53332287348809) (lf 53332287348809)) (node (lf 62129856946281) (lf 7305649321597894688782) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8560118009301034123400) (lf 3375481) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1035945575395639430) (lf 139649520484396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17114587351) (lf 16845684774) (lf 17114587351) (lf 17114587351)) (node (lf 2023543) (lf 7305793441184017317910) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204363) (lf 140204444672183) (lf 8707610890496253411364) (lf 1204363)) (node (lf 95119232770189) (lf 3473791) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 138550545711156) (lf 57729796874249) (lf 57729796874249)) (node (lf 942147) (lf 138004548485228) (lf 942147) (lf 942147))) (node (node (lf 109962438189190) (lf 69826975227999) (lf 891820490170613828) (lf 109962438189190)) (node (lf 12148170899) (lf 16912449571) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 9371846801737359360040) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454227529) (lf 8559928836122088685576) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5838921751) (lf 3359023) (lf 8560262136579375169606) (lf 5838921751)) (node (lf 136901614297257) (lf 1135024764781297750) (lf 136901614297257) (lf 136901614297257)) (node (lf 16443482329) (lf 9298059833138968330294) (lf 16443482329) (lf 16443482329)) (node (lf 130307900154029) (lf 9003074032256896827400) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 88859811120685952352403462) (lf 3391835) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 21475369022) (lf 918839882200645648) (lf 21475369022) (lf 21475369022)) (node (lf 136904298930377) (lf 1130511268005314572) (lf 136904298930377) (lf 136904298930377)) (node (lf 1085498367919587504) (lf 130851414065166) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 4630814725) (lf 9372058511608756486326) (lf 7969885242734605287460) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 131948912074768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 136352327729216) (lf 128107132035269) (lf 128107132035269)) (node (lf 8929278100447367282850) (lf 16845930564) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797105876965343236) (lf 3293443) (lf 1044953872617767000) (lf 9887797105876965343236)) (node (lf 134702322573461) (lf 1135014319756378152) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879004368910) (lf 9298239969427482083368) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 128108608430249) (lf 7969732104954111623176) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 153937533632520) (lf 3359035) (lf 8707908156658962727000) (lf 153937533632520)) (node (lf 417835) (lf 12885426192) (lf 417835) (lf 417835)) (node (lf 48934106488855) (lf 9298077853035035983936) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298240007367613317292) (lf 101166882062348) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 57727112224777) (lf 3342691) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 1135039055815114768) (lf 1728707) (lf 1728707)) (node (lf 1810635) (lf 1130494775867523092) (lf 1810635) (lf 1810635)) (node (lf 68727597867123) (lf 11812372500) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1543626759) (lf 136905641238745) (lf 101166882275366) (lf 1543626759)) (node (lf 131403519221903) (lf 11677491246) (lf 131403519221903) (lf 131403519221903)) (node (lf 630859) (lf 123159664394326) (lf 630859) (lf 630859)) (node (lf 16443613413) (lf 16846028880) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448974183116652550) (lf 3244301) (lf 1107994372333289542) (lf 9961448974183116652550)) (node (lf 1499191) (lf 900827140072210486) (lf 1499191) (lf 1499191)) (node (lf 53331750395921) (lf 8265006131814288850990) (lf 53331750395921) (lf 53331750395921)) (node (lf 9150666052578913616040) (lf 1044931879700856840) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1466531) (lf 3342661) (lf 1466531) (lf 1466531)) (node (lf 8389140541) (lf 1134999473395925008) (lf 8389140541) (lf 8389140541)) (node (lf 135804116164807) (lf 8855446073854818779212) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507192090799) (lf 8707836057283482812428) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 128104984289445) (lf 3457393) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 139649252048936) (lf 1630279) (lf 1630279)) (node (lf 1810637) (lf 138000521805862) (lf 1810637) (lf 1810637)) (node (lf 16443662517) (lf 7305658333195195957270) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1122313) (lf 2089211) (lf 108862791794726) (lf 1122313)) (node (lf 132503030849705) (lf 13691805772) (lf 132503030849705) (lf 132503030849705)) (node (lf 100344827885064449117683724) (lf 8264925063722461151272) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986798631) (lf 1130537662861443182) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 3195173) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 135802102669463) (lf 1144024264971190339) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728595) (lf 8265006135112823734324) (lf 1728595) (lf 1728595)) (node (lf 68727060930661) (lf 7674737322161552801800) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 125905692565637) (lf 3457359) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341871) (lf 1116988373152940048) (lf 8523341871) (lf 8523341871)) (node (lf 5973401673) (lf 1130511267736879112) (lf 5973401673) (lf 5973401673)) (node (lf 13577312605488510992464) (lf 9002749776382260445198) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3154468875) (lf 3473785) (lf 3154468875) (lf 3154468875)) (node (lf 57729259987013) (lf 109962840309806) (lf 57729259987013) (lf 57729259987013)) (node (lf 12986944728738600517712) (lf 138001998282822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 69827109511255) (lf 7674737329858134196246) (lf 69827109511255) (lf 69827109511255)))))) (node (node (node (node (node (lf 155659) (lf 69826975260727) (lf 118757322850326) (lf 155659)) (node (lf 11745452171) (lf 3375485) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 136351119769646) (lf 57730333745223) (lf 57730333745223)) (node (lf 1585320401323098192) (lf 138004682637422) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 2751602697) (lf 14020088513050675347548) (lf 118758396592166) (lf 2751602697)) (node (lf 132504104607913) (lf 15033172003) (lf 132504104607913) (lf 132504104607913)) (node (lf 114912724082829) (lf 7379517376979811090472) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257831) (lf 16846340214) (lf 15638257831) (lf 15638257831))) (node (node (lf 945853788350218387) (lf 3162407) (lf 114362363281476) (lf 945853788350218387)) (node (lf 7010591510958326464662) (lf 1117004868713644108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990867) (lf 9371846808334429126708) (lf 1990867) (lf 1990867)) (node (lf 68726792429645) (lf 8560226073697495678984) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 8412526037914533249156) (lf 3293521) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292335) (lf 1008905279020367888) (lf 12819292335) (lf 12819292335)) (node (lf 8120901705) (lf 1130533257969762312) (lf 8120901705) (lf 8120901705)) (node (lf 132507192107241) (lf 8560036925811680657422) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 7158066364012550996100) (lf 140204310421687) (lf 1044931881579905060) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 1335312) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614661) (lf 117659958689846) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876163) (lf 2056376) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 115457101795695841518534718) (lf 972886382975057990) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 17046683715) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854107422429315212) (lf 9298077839840896450600) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129453998121) (lf 8707529810309797806088) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14429642887) (lf 3522863) (lf 130855172161606) (lf 14429642887)) (node (lf 864792845495992488) (lf 1135039060579942512) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16443482309) (lf 8855446061760190873654) (lf 16443482309) (lf 16443482309)) (node (lf 139104396091565) (lf 6051171644292049518604) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 100617059360903) (lf 3408225) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559217) (lf 1117002666804314128) (lf 12953559217) (lf 12953559217)) (node (lf 1007709) (lf 1130537656284774412) (lf 1007709) (lf 1007709)) (node (lf 1990771) (lf 7305649324896429572116) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10000375941) (lf 66528306077785) (lf 108862657576996) (lf 10000375941)) (node (lf 11142112669538808283150) (lf 138551552344080) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107668971721) (lf 123158724870216) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258149) (lf 1130533262130511942) (lf 7047258149) (lf 7047258149))) (node (node (lf 94567463469188) (lf 3482023) (lf 15570698344) (lf 94567463469188)) (node (lf 134702591025317) (lf 963864889196724268) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448785) (lf 8264952087519248678956) (lf 5436448785) (lf 5436448785)) (node (lf 136904835899561) (lf 828753600028393480) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1826959) (lf 3408193) (lf 130856380121176) (lf 1826959)) (node (lf 2056381) (lf 16107044880) (lf 2056381) (lf 2056381)) (node (lf 103367511432038939215151174) (lf 9298077857433082495048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856897071) (lf 1107982274752593932) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101716168335525) (lf 3342697) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940559313576148996) (lf 95668786282536) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1728715) (lf 16845537300) (lf 1728715) (lf 1728715)) (node (lf 66528306044981) (lf 108861583835156) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 4765048839) (lf 1121531563521933496) (lf 11812519974) (lf 4765048839)) (node (lf 131403384938639) (lf 12215148598) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 131956428636256) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 14496235547) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 3408145) (lf 13960151120) (lf 44531361898509)) (node (lf 11437512784544503578646) (lf 918844286085726280) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 62128917192721) (lf 8855446057362144362542) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906726059) (lf 936849886690279432) (lf 15906726059) (lf 15906726059))) (node (node (lf 55528894341157) (lf 3342663) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559213) (lf 918828887084204048) (lf 12953559213) (lf 12953559213)) (node (lf 9076798002144061571270) (lf 9298240000213807661152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140203773452463) (lf 135249326424076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 128105521225897) (lf 3195253) (lf 128105521225897) (lf 128105521225897)) (node (lf 118210990497927) (lf 109962706092076) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523620447) (lf 1130517866820010022) (lf 8523620447) (lf 8523620447)) (node (lf 136905641205941) (lf 972874286602321942) (lf 136905641205941) (lf 136905641205941))))) (node (node (node (node (lf 1204357) (lf 69826975031351) (lf 130851950936086) (lf 1204357)) (node (lf 59926403915789) (lf 3473789) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 105565196386356) (lf 57729796874309) (lf 57729796874309)) (node (lf 15101305041) (lf 1441915) (lf 15101305041) (lf 15101305041))) (node (node (lf 79791760605864921497911300) (lf 114852565098911132447113276) (lf 107764488994884) (lf 79791760605864921497911300)) (node (lf 1080969475564880040) (lf 16107044899) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 130306155323589) (lf 8265006128515753967656) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781959) (lf 7969624018563054534664) (lf 16577781959) (lf 16577781959))) (node (node (lf 1243022085866012676) (lf 3309863) (lf 8707908145663846449220) (lf 1243022085866012676)) (node (lf 9076653869361651826838) (lf 1144026463994478659) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309182611) (lf 9372026952319524274228) (lf 16309182611) (lf 16309182611)) (node (lf 110016382146554406048989228) (lf 8560262102494514708488) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 56628540153895) (lf 3424599) (lf 56628540153895) (lf 56628540153895)) (node (lf 17114325167) (lf 1144013269854748688) (lf 17114325167) (lf 17114325167)) (node (lf 16711885015) (lf 9127026696) (lf 16711885015) (lf 16711885015)) (node (lf 132507192074417) (lf 11812323342) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 2483101701) (lf 140204310192311) (lf 1098979475154960420) (lf 2483101701)) (node (lf 103915460010125) (lf 107213926793232) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013063) (lf 138550679928886) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892547) (lf 1130522266879852612) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 1148555360443547838) (lf 972891880533196880) (lf 13624500363)) (node (lf 64324987297813) (lf 878301994170105896) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747471) (lf 9150548923247225389096) (lf 7449747471) (lf 7449747471)) (node (lf 108807456308923179341512744) (lf 792716006916276232) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5972877333) (lf 3473717) (lf 8707836094666878156880) (lf 5972877333)) (node (lf 1116998273120764072) (lf 1144050653250650179) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 990910679371776148) (lf 9298239977124063477814) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 130307497500845) (lf 82472767504396) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 8486285992611741450374) (lf 3514795) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 1080976068271767568) (lf 565315) (lf 565315)) (node (lf 778267) (lf 1130494775464869902) (lf 778267) (lf 778267)) (node (lf 16443662547) (lf 7305658332095684329492) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221666949) (lf 1693419988130267224) (lf 9002983975657512042532) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 11274838056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560262142083443769540) (lf 139651399532616) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564549) (lf 16845946950) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891447050372) (lf 3178761) (lf 16376004724) (lf 918828891447050372)) (node (lf 134702322458773) (lf 900815593925050414) (lf 134702322458773) (lf 134702322458773)) (node (lf 7584096337) (lf 9371864818334892130348) (lf 7584096337) (lf 7584096337)) (node (lf 132506789159081) (lf 9076545756577952743432) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1335331) (lf 3522881) (lf 9003074085033454960744) (lf 1335331)) (node (lf 1466539) (lf 783718697226534928) (lf 1466539) (lf 1466539)) (node (lf 103367511432038939215052822) (lf 9371909869724328706120) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523735147) (lf 7969876222341210996748) (lf 8523735147) (lf 8523735147))) (node (node (lf 97318121824393) (lf 3195245) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713432342661) (lf 109962437656616) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810525) (lf 1130533258909286422) (lf 1810525) (lf 1810525)) (node (lf 13724918087124272316468) (lf 8707908119275567382548) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 13355786375) (lf 1121530463204868280) (lf 12349390886) (lf 13355786375)) (node (lf 8781505959783715651726) (lf 12885450816) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 136355548954736) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986815079) (lf 1130534363923857512) (lf 7986815079) (lf 7986815079))) (node (node (lf 10035389073414974177288) (lf 3391763) (lf 1062977067757174888) (lf 10035389073414974177288)) (node (lf 101717107957927) (lf 963880277192015939) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353741) (lf 9150666020136072118318) (lf 132506252353741) (lf 132506252353741)) (node (lf 9224444023324234301610) (lf 12349145096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99517413531813) (lf 3539273) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091053) (lf 1144008871808172048) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061472918) (lf 1130481580922486792) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144046262788341934) (lf 6125057700878335901710) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 8560118009301034123428) (lf 3252619) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 963880284776317062) (lf 131952938975276) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101321431) (lf 1130534359494672422) (lf 15101321431) (lf 15101321431)) (node (lf 16980549813) (lf 972878684648833046) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 1204359) (lf 136905775538359) (lf 828753601907441700) (lf 1204359)) (node (lf 97318390292645) (lf 3383707) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 123157382692916) (lf 57729259970569) (lf 57729259970569)) (node (lf 942183) (lf 138002669437008) (lf 942183) (lf 942183))) (node (node (lf 109960357789828) (lf 1139548160517701820) (lf 127555698294888) (lf 109960357789828)) (node (lf 3557187603) (lf 16644333688) (lf 3557187603) (lf 3557187603)) (node (lf 130306155323533) (lf 8855337967672552390696) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908841) (lf 6124958618387998687240) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 3391789) (lf 8560226107782356140102) (lf 1237015)) (node (lf 136901614297269) (lf 1117010366271782998) (lf 136901614297269) (lf 136901614297269)) (node (lf 16443400389) (lf 8265006136212335362102) (lf 16443400389) (lf 16443400389)) (node (lf 132507057873069) (lf 9076842994153359736840) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 88859811120685952419553314) (lf 3211609) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223028284) (lf 1116992771199516688) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101272265) (lf 1130494775330652172) (lf 15101272265) (lf 15101272265)) (node (lf 132507057660081) (lf 8707836058382994440206) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 4630618117) (lf 9372063017957968232630) (lf 8560172045895129923620) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 112155286855696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119310502125705) (lf 117660629778496) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925283) (lf 1130537660042870852) (lf 1925283) (lf 1925283))) (node (node (lf 24740152582149) (lf 3187075) (lf 1098992670099800144) (lf 24740152582149)) (node (lf 101716973740181) (lf 918841537642201128) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322920481182422974478) (lf 9298167911833444024360) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 132506789404841) (lf 82472499068936) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1261056275651919880) (lf 3473719) (lf 129756331606096) (lf 1261056275651919880)) (node (lf 516147) (lf 11677319184) (lf 516147) (lf 516147)) (node (lf 1098999269854576788) (lf 8855337980866691924032) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8855504637150434525356) (lf 8781388846397831544844) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 22542605918217) (lf 3228003) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 1117010363385823248) (lf 1614019) (lf 1614019)) (node (lf 104576584825608356753915930) (lf 1130533258372415502) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16309182643) (lf 891809493175287828) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1006706695) (lf 136905775456473) (lf 9076843009546522525732) (lf 1006706695)) (node (lf 105015240155303) (lf 11543273516) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560262142083443769480) (lf 136353133035596) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443580645) (lf 1130534362313244752) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140973575) (lf 3522827) (lf 13154844740) (lf 1140973575)) (node (lf 9002839869819446395028) (lf 1116999922052169780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843418185) (lf 7896026214343152943150) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855486620552901755048) (lf 891809492369981448) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1351843) (lf 3227973) (lf 135255768875116) (lf 1351843)) (node (lf 1548349) (lf 1008898681950502928) (lf 1548349) (lf 1548349)) (node (lf 135804250415303) (lf 9372026963314640552008) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523735087) (lf 7969930265536739541004) (lf 8523735087) (lf 8523735087))) (node (node (lf 128104447402121) (lf 3285391) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758931077) (lf 131952670539816) (lf 13758931077) (lf 13758931077)) (node (lf 1843421) (lf 138000521789476) (lf 1843421) (lf 1843421)) (node (lf 16712114419) (lf 8560027923010472411158) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 11208417415) (lf 1007731) (lf 107763280150566) (lf 11208417415)) (node (lf 106114751783085) (lf 13423370312) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551661581) (lf 139654620758136) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927751) (lf 1130534364192292972) (lf 7449927751) (lf 7449927751))) (node (node (lf 1543675923) (lf 3490073) (lf 16376070260) (lf 1543675923)) (node (lf 135802505339063) (lf 1117002666804314179) (lf 135802505339063) (lf 135802505339063)) (node (lf 131956429430988) (lf 9372080992216517935150) (lf 131956429430988) (lf 131956429430988)) (node (lf 68726792478797) (lf 8560172030501967134728) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 125906229469349) (lf 3539277) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523358271) (lf 918829986595848208) (lf 8523358271) (lf 8523358271)) (node (lf 66526963769431) (lf 1130494775062216712) (lf 66526963769431) (lf 66526963769431)) (node (lf 62129856946257) (lf 7969732108252646506510) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8560118009301034107016) (lf 3408249) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1646665) (lf 98967723868206) (lf 1646665) (lf 1646665)) (node (lf 1827031) (lf 12349472795) (lf 1827031) (lf 1827031)) (node (lf 69827109511283) (lf 7674728322658879438870) (lf 69827109511283) (lf 69827109511283))))) (node (node (node (node (lf 1335435) (lf 136905775440087) (lf 91270471270436) (lf 1335435)) (node (lf 130303739125925) (lf 3506559) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 139650057355316) (lf 57730333745161) (lf 57730333745161)) (node (lf 106994141370981130044981282) (lf 138004682702958) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 109962438189188) (lf 14093884496544902529118) (lf 936856486444400708) (lf 109962438189188)) (node (lf 16308936883) (lf 16912769148) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132676) (lf 7896125290236420390952) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66527500738633) (lf 8707502788712033533960) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12282159251) (lf 3408175) (lf 118760544075846) (lf 12282159251)) (node (lf 106115288703145) (lf 1144031961552699459) (lf 106115288703145) (lf 106115288703145)) (node (lf 14832836757) (lf 9371846809433940754486) (lf 14832836757) (lf 14832836757)) (node (lf 139104396091621) (lf 129751499767816) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 100617059377319) (lf 3440987) (lf 100617059377319) (lf 100617059377319)) (node (lf 21475369020) (lf 918844280247222288) (lf 21475369020) (lf 21475369020)) (node (lf 1117015867454570696) (lf 1130512367516958732) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8892402629997261095088) (lf 135249460641806) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 9463472261) (lf 2039929) (lf 8560181053094384680996) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 131954482479120) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455598217) (lf 138551351017536) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876069) (lf 1130517868967493702) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 1062968271127281752) (lf 81000834017446539126980612)) (node (lf 103916265447589) (lf 1144006672785104936) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 9372026945722454507560) (lf 1712209) (lf 1712209)) (node (lf 136905372803301) (lf 8707601867903835865096) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 221203) (lf 3391803) (lf 127557845188696) (lf 221203)) (node (lf 94905178124558540946620442) (lf 13422362640) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 65426915254295) (lf 9150593972437638709312) (lf 65426915254295) (lf 65426915254295)) (node (lf 1957999) (lf 891809492638416908) (lf 1957999) (lf 1957999))) (node (node (lf 1333088032240467976) (lf 3178857) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1613893) (lf 1135043453861691408) (lf 1613893) (lf 1613893)) (node (lf 2056413) (lf 138000521658388) (lf 2056413) (lf 2056413)) (node (lf 66528306159669) (lf 936849887495585812) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 2617368583) (lf 136905641238713) (lf 882802295128490022) (lf 2617368583)) (node (lf 96218744414351) (lf 13087653934) (lf 96218744414351) (lf 96218744414351)) (node (lf 7181279307) (lf 131955757547606) (lf 7181279307) (lf 7181279307)) (node (lf 15906676933) (lf 1130531064315183192) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222795) (lf 3162383) (lf 13289062470) (lf 11745222795)) (node (lf 65424633258023) (lf 963870381587324982) (lf 65424633258023) (lf 65424633258023)) (node (lf 62127843418129) (lf 8855337970971087274030) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449976939) (lf 1107982274484158472) (lf 7449976939) (lf 7449976939))) (node (node (lf 1351717) (lf 3162439) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 1144006672784883728) (lf 4094074925) (lf 4094074925)) (node (lf 118211661586583) (lf 9298276018015710412876) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203907735783) (lf 118756651761676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101716168319113) (lf 3482023) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839069255) (lf 95669054717996) (lf 5839069255) (lf 5839069255)) (node (lf 2072797) (lf 101166210138139) (lf 2072797) (lf 2072797)) (node (lf 139104933028069) (lf 8560036930209727168534) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 4899020807) (lf 2056435) (lf 8560226090190170095654) (lf 4899020807)) (node (lf 132504104607919) (lf 14362001443) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939109294114947084) (lf 9150368779262130241576) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 6912794663) (lf 1130538762373087342) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 3227941) (lf 108864805060676) (lf 12013707411)) (node (lf 100617327796375) (lf 1144024269602144328) (lf 100617327796375) (lf 100617327796375)) (node (lf 7718232147) (lf 9371810779537410097204) (lf 7718232147) (lf 7718232147)) (node (lf 62129722662989) (lf 7969885227341442498568) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 125906229436549) (lf 3490127) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575607) (lf 1135002771930857488) (lf 12953575607) (lf 12953575607)) (node (lf 8120901719) (lf 1130512367248523272) (lf 8120901719) (lf 8120901719)) (node (lf 1657386792662171752) (lf 9076536752677232869390) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7181033515) (lf 3506553) (lf 7181033515) (lf 7181033515)) (node (lf 40136939708425) (lf 112161863598126) (lf 40136939708425) (lf 40136939708425)) (node (lf 12986944728738600517712) (lf 138002669371472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 69827109511223) (lf 108861718052886) (lf 69827109511223) (lf 69827109511223)))))))
set_option maxRecDepth 524288 in
private def p41939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19cc031819aa5b31eb442a883887db0ee41f652d783d6113404e42db80ea0fc20bac17502260b5e16d834305ad476e03d91daa5ab17dc2b552d38aae0fb2968c43d0cb21b4a967c03f012a005406552cd82ae01240c0473d81fa045239cc73d0c461ce2965c347068222c2964c4eb0bb212a2963c8730baa02ec92a870b042a4b16507891993be2462961c6710d614b060fd824ca57f199c0c452bd860a0bf40f745198a32173295dc0a5018d4ae63d687f2a56f198c3f942f785ee0bc41aa4f5981763d6295ac387060d4ace476847d12a225da8bec24d10ea45f2958c0bb18a5271e4a189c682d3054401a820f02d14abe05280ca907704748094837906e18b441d52ada16642d43ba90b0a55705640d9c691036512061c08480a553038c10180a504794a9e17392a5943624d64fd8934a54721f41aa52a1846e08fc10180c8a53f20d441983050ad14a7605280c8a537141c3dc49e7940a279a94cc2b702294a5e0ad8203004d4a56120876aa527006431e52918762019c1f14901920227ae4eb89eaa51f0a6c1aa528d82b21a3431e528ba2fe233a944c1d30d1a01b40d75287940a2342942d17f137d261e4d18986a50710742018d7ea5030804134516f90e645ba93fc63d10fe1ecc2e6527d8d021b5293dc15123a605b2504c375072d230e50488c3134e18024fcca0d1096231646289f8a4f30d7444443c5875e0f1293bc8fb24eb280c4af527382a205a2444c873111149c60358096a4df21cc1b08888a4db1a0436947af90fe1eba935c3af0c8a103c1e252698ed608041aa47af8f5e1732933c64508261ac2932c7ef112903462fc839111610336066800d01a1498e9298600a4c317741e584a0a4bf21f42fa882f115d497636584ed0f49496e1c2887d102622ba911c375244549663f587d90c79495e43a87fd113d49561b1870b1119494e1cd9251935a26bc4a6489790fa0e142f888af0d120da42ed88970dc602f2927c5f124951206100827704dd11f623e85a5090149362ea870122dd492e43e8385116149262f08896a48f133c922c749227102f643d8895112e1eb432e863c800f09fc3ce4001800e000423880bc813f055c0218665058e077c0c3409d813e002c04e48bb80d6027245cc009117622e2921c6e908c90fd603c83f4a48321f440988af0b821ee291fc603114a48f68b489a4a47726a447ac9fb11e90fd61dc85650d1e0fd291cc38f116548de0ac82f903aa06c291ac64702d148ce1c588aca4631e443b6522f8f3210c436d45278a2e149c2e6522d82b21a1c0e881aea4570a8c1aa52298bba1292913c7e910d5489614d8308a4470d741cd5221940626fa90fcc5701762fc290ec35b22c122ce43e88b287df0ee41f749ed8a0a17324eaca0313a922fe45f89eca437157c2e6521991fa270290bc66700a20f6a90ac9a312b5460e3cc918291fb281447e43ef8ab210bc1f7521388622416342920a918303fc1aa425791822412128c25704a20d52908c0bb17dd26664eb8998a41f0ee41f7520da3de1152905c3b907e14826345869304d547fe1dc91fea40f05c401352058e7e09ba8bdc6610e6d221e439888692fb45ec4be52038dc61da2900c87d03661a3434888b2a3ff1a4c1f851fd8d2206c28fdc159036525e64bc8a17134947e63da8838a3ef18cc3f951f5840209ba8f9c5dd0a5d47c634791ef87720fd28f6d1d90c0547ae1dc869307e947a60ac86930365479e2ec84eb094147963788780a3c7141429a48dd93de23728f0ca1712f123c64eb88f093a327bc4e851df90f6225a8eeca0512a9476e34981b09317285c4c548c7918e25f248bca0b122d47668b589a6932726bc4c951d7918a263a8eac27b0755474e4ad89a3120547462f084a6a39f0d9c8d551cd8de21e124cbc955140a265a8e5c3250da221b2456c87d115947264aa8a05138145d60fd870322e9471e3e28361111547163718734a36b46d43c04a158566285450b8928a387080413551c18d061b4a36ec2010e5e05cc11b46db8db6188436e51bf8c5a18cc3b451bd8c42188c3b451bb846a0d540af8293056146e63448834a36f1e0c8daca15142e27628d9c11307ae14da4eec8c713b946c68b48a06a35f21d42f68749113d46b60ad815d06a946ae100823aa2c321d43a49160a3530d1413551a790f60dbc3988898a34b1a943c148cd919a24c417351a386e646128d0d167072d23ae4a680f111932324475519f82de0dac11a519d928e24ae505892aa3370eec1de85cca333121c2e65197818a05e411e5195856a462a8c9d16d0f0946463818214a31f0a6c8c5518d86ba31328c5c20106d60d528c4c8730f8a0e5c4449167a2d6251a4edc87306c61c0c3c089d913b623344618979141222342d09166a30f093419e82e6a30b0a54173518383ce0a3a8c0c8fb22ff280c483476fa2ba0e723b6c76d0c561dba4a7c3971197232c4a749279196249a4d9c8750bda229245bc8b71366187a8bed177114945ee4ef8a1ca2f309348bbca1d1247277c49151758f0245ce12689d9123b285c48e51718a0a14c28b7c781111a45b64ed916b941628228b4ca171429459e2d284b8a2cb0dac11b51638c3e26fc50189b2a2c30ddc2f688a522bf0e6c8aeca15142e25128adc4cf073f1794301439d873e0cc41ce460788c2127a302c6070b4218128acc3730739) (q (ReplayFast.packedGroup 6 0x20ca926d1bd24d948d625684ab1ef5480612d91c78d1a06ba8d9c69307e5464634283f28adf1a242b74a178d224a7a505c1cd26f12816439924c9407011c9cc49fb86c64b1a4f8c159240127be1b1919093c70edc9d349df807e4e2a4ebc0692715272e203936e93930edc97449bd80ce4cca4ddc3b125c526e607f9298936f054491a49af90e649524d6c87b24c9225e44b924e934717ac92b49a18bba46ca447c873111d05b60a8816c82d705440b543c1875e0f021e1c3af07850f261d783c8833b054c0ce419582a606521f1c3b107c506660a98198832f054c0cb48a190ea2282453c875114d228e43a88a2913f21d444f46dd84ea1b724a8c873238d222e439888a911b21cc44648a590ea22921e3c413078d028e4a880a29277254449d48f992a223e2476c95111d923be4d788ee92ff26bc4d64975935e25fa4b6c9af12e9250e4d7896c91ef26bc47b48d59286235245ec9a3117925964d1896492e7277c4b9496b93be25aa489c9df122523a64ef88e88f5727ec3d5492d93f624b246bca0b11ad22d650588b481f7282c07d4971941625c24cdca17133516de50b85b69263285c498499d93ae27c24c2c9ef1309236e50288da8a07280c2814009940600223d5c9e30f551b864e586e093372724370461f937a187a4c4c9bb0c3d25064dc861e927f26dc30f45b7933616da477c9a10b6d235e4ce85b68a072624281433f92820cfa45ac93f067d03ee47780fa8147235c0514009916a002245ec8bd00114eb63198734a7571a2c1f653a980d64cfa982c06726090b6e1dc82daa57f055c95f529b90fe4a6a0b4c64d02d14b2e2f892caa4870eec921524990f649221f7c07907dd1ee643f87b88417056c10548ab90fa22aa457c87d115d22c643e88b0835f05640d741ad82b206b2232c3bb08c906260ab8188830f055c0c3418382ae060a0c2c157030906ae0ac81aa8ddf2204377489590f62252449c87b1125224643d889087e70ee41f942a782ba0a9a0c0c1570301226643d889887b70edc1ed430580ee0c129b1c68f26c548de03b9236a66b01cc99a525f8716497a068c87d01a147a603d91e8a42f0edc90b51a78bc2469a030c06100ce3dba9d3c49107b54e961a7834b06114e8e28285669177079445d51fd83a6476a0cdc67302a647f40cd423f80da05640e78259035d08e611c8345047d4e86216920aa73f1dd4355539d808a10b404d539b80de482a1e3c03b078d4e6608a801d018d4e5e03793958d16482a9c9c66f23fa4b929c6c6e30e654886036938c920f19c4483922125854cc632f9330a7230cbc147918b05214c3e0358094a5130a3c148918f870e463a132c1e5268906c60e9806d02b24a24346826104ca06c24afc06d03a64c5a488c9431221241e0a983b1120e257c0cd930f07c506c60d8938f85de0d529c6c1cf01294e2e0f28094a71301a404b5387812a4e1600680e2a7074a143575381808a110c187537f8256003c04a537d8d121b8c31e51fda50a1ac2182c159060a47f29bdc15905f61a440d6537982b206c40d782ef04a14c5e0ac9316a5a71a3c96943c7875e19141e3499f8762267a294c69105f64b6228cc5290a314dde0a9824503314dd61d783c6a6e7054c0cd537181ca023a0d9c07702b20c140d9536f8c86211c96151db82b2476a9b6c5d70c25267e29e83e2931f151c2db898f13f6267a8edc2f923b54dae03a91eea62f1a4498b53698dca17329b3c07b23d5271e4e388d4a65f158499753659222187c4a189bca5bb01e496e45158a2a17329b1c3b900f215941f953618bba14c291fc5e7247d273e50289cea6bf193c3e748df9406237a9aec3f7012d4d6e020809aa6b3011404b493d942e24f419f535787520a4298cc68526314d5612a8354a6a71eb44195351836a02729a7c6330ed50fc61dc868508720fc29a6c15923b527ce40889f3122114de411830c8a6714cc2dd8536a6970d9c11a5349904615b29a3c1eb01394d160208094a687188c3b553418d061b5299fc03f01294cf601f8096a64311149905331876e012c998533b87524c74197832d07124ce616082b706a94cde36f870ea5bb1a141dc843525b94cd612c922ca6670ec417092e3260a4bde97b8964a66312741ed449b8936122c2e653198cb24c62997c55d0b994cb62ad812aa65709040715329808e0322993c8130c794c9621586d693e7250c4f949b5940a26d430f495b82b206c245fc8bf12b54c8e342842b2643196436c531f814a038a98ec047014e0864063531b8dc61cda98cc42b0da54c5e17d81b0a62b0ebc01883c6a6271b8c3b553118f0e1a043b5530f8a724c3616e812aa6171e1c901528784120d524aad28712a94c2601892eca60f054c33e82e103354c160a9867f033548de3439236a6070ec433d853b07c54c060f2809ca5ff1ea440852fd845208641aa52fba3ba258297cc83710721a2492752f79346243a97ac5c3093d4bce344883d0aab18cc3b845538aaa154c2e652f18d624bbe93a89bea5db0ebc32783c68adf20d43b2863c8adb15b42e0856ea3ff01ec8ff52eb8a0a15aa974c7ad0cc618f2973c04725394b9617092daa5c719ec2a283e291a7268c469430f80d6026a186c30d06920c3a970c65710ba1b6296fc65710be1b6296dc15325b5242e457877091c7037448589ef11c54b762ac83f2a5b7) (ReplayFast.packedGroup 6 0x2c0d7543d80f2483aa1dc65b008606128c8c43923214c9632c9324a87319fc0cc543781fe0a9a7c0c0731f0150d60808114a867093419fc923067d50c61c888aea85f17c4457542d80ea4e52a15c6670876278a7bfc0731efd50a60248184921f243c1fb88d3011d500e0269402a84f194c81a542586aa508e3d882a6a4db199c028926ca84301dc17c895aa83f013433282cf030d26364c68546815302a4921541d8c46082c1aa541b8dd6082a9b8c02b00ae4dc2a0cc77309ed476e0e391daa82f07641638186a82b120c2e65413808e1cf4154936f26e95046308940f875205328ccc4952331503612284a8a817109c4f15409858a0452a03c659087a278e02589e2a5ef072c97b53ed8cb24fb2a02c047018d500e0f0865b28030b140c353ff80f224129fec65307894fbe34293eea7f71e6421e86d6a7f3118437753f78d0a1b5a9fac29b06154a2e33c805901d20914047928b03314fce3cc8290a7e3218c22386daa7df10c416d4a0b80ee4bda111c223141618840c38185056a085c128835505e606aa111c223057e06029f6c42b07b54fae34981aea70b4e1404b53e98a7218442cf53e7878a472435753e580da025a9f1c665030d4f8601e83fd02d6486496153df85360e1c18553dd8b7215aa9eac62124154f4e021809aa7a30dac8d553cd8cb606129b7c95d04ae05aa99dc1eb01354cce021930ea657010c04b530d8ca649cc8e99374a5ef1a1c32d926d92b606bc0c3918f030949563338186a46b0d2c11d51eb889202728e3c7990dad416e3338184a0ab08940c243f180de0fc2826c0430301411e0378904a08b23f40b550418086025281ec433012d40e612e931ea06b00f49ba44a98ce606ec0cc44a3894616f4254502ba2fe40ac982801d261940ae33f806722fe4cac0cc4fa78e521e7a7c0c2670d1a47ea7bfc267238d267e97b92988a3f0e24185450f8a1e1ed408345158a3e1452030c065133d00067c09049095a018482484ad00013df61bf83aa9eef180446b89a69ed70a6c1684f358d2206ba000d3cd27a2000479a81d300da4f347b58094976f15e45db4f7585464a6a79acf3520553dce104863c902314fc4084f7193821aaa7b5c04523d6113a7b4c62b0e653cd6000806d23d5029e37580a704153cce1e38dd9a3921aaa4b1c68924a90006000902884cb1a0432a87870da9036e32a86d480033e040009049095a018205fc32d25120cba030d3cd0872411a000c001095a4122004d1dd0781000680f9049279a00049e9806112c6002481f84372095002605f805f107e099421b8dd91faa40ac1d4904500123e9c99d8f3301ce4cca004c673075e017c0a980f700764134799904124d6254c8bf800901b60672132d03d00de09924b1d3a912c6039c79a84371e650186824904700de0182793c06f012936b6237926a92c702fc1df806b12c610dc799803726dd258e132903c817f02fc21b93d4817f40f4216903480c312bc82a91ef108a1a3c345905a80034f4c9e683f7209200042268439088a02fc6d68f6f1eee3dd47b980610cfe40e47b5853d07c625844b191dd133a04bc7b48f71246a3c9c99d8f7f10be3df291ac03724d940e633f806b27524c3c793800f005211c409582dd0786254c8bf819d048248d4340878f0ed64c4c147828b0dd60e9c11e40bfa79a000421c90492072412425680bea0871e3c93e5033845a4b3a46ec6570d06214436a40bfa79a000421c844d27a602fc01f933f002a40ac1d480c911ba053246fc5f30c2523762f985d90c2502fe9e680010872111481993d307ee41247998471006e0284073805f0786254c4ab904311be23743c780dd017e4f6e120820d05154f161c58354a08b0b74170832d10b64112999c0a1253200dc238895312ae237c46e80dd017e09041068288a083119c23792cf045a4102826c3af00be054c999400180023e0281cc4ad2031000600093c520913eae2ed88909ef7197c39949df8c821dec3554001a03e4f34216806f07ee41240008f791ee619cc3228f7113be3c9c94c91dd13821aac3bc8f7b1e6f1a2c8f74001a79a01bc21b904920620004132c4af23de1a2c8264001a09240e4037826500de277c1d7805f02a612bc82a91ef0d163eac79b803b078e039c0508000a0734f34216904900de40e29c9c64527254f662eb852ea7af175c2e653d5888640ca9e9d02903ca40c29e8c437208d415625791ef0d16415281cc4af23de1a2c81c5333814200dc99952ff8222041a94cc03725313dfe41f88591efe0b8497f53cda79a3e029e7c11d07c54f3604e9029276241240f284ad20554f2e1a08310a79301149e3c65907b54f162569046a7870a6c16953c18d06216436c53bf83d202729dec04500de025a9ddc03b25d94ee605480c8a6a71a0c4289352a6674ccc94c52fba5f60f8a9dbc52f276b171c2504985930a255a9d9c9bf0d55410e25784ad20854ec6037920ea32301bc8c853af8bf205229d3c46301614e6645e890ea6f3217429a536f895a40fc7999033203202841d7929902a6017c000c95312ae002446e8000a66700244a952f7a3924b1a81bd037207e103c81952e9a58e191401d92e3938247749ba4987930e2712963c6450d5d4a7e97b9304a53311c4935503788060fe481b526d88e20f0a932c65f07b5495e363885710ba1ee431e5255a37e))) (q (ReplayFast.packedGroup 6 0x46261ae9188ab630af4ad8505b80a2416aa7ec36929f950ee0f1943aa79311149e451b380f646ca95fc051257d4df61c2924b26fa22baaecc87b282953661c787670346470a108d4d90421575e90b9331046906960d2806903e157560cf92b4a8c317aca3055d38bd60ddc3fe94ff073957462f8838b115d573e2ec84ef0c2557361ad83948df71c1437d55cba15e04c47f255c98bce1802ae3d5c50c7a21fc14f918aab8b068c3b091c2ab871d8c06842dfa2d2229445085af05be24f2ae0c5790c0946a613f91a9075556fe30095bda47a228aa21c387288550c62fc9430ab771f8c44955b9869e0d0c0b78236ab6f137c07855b58e624922993c819264d4ebe1c885f901a222bc3af932689330e449d74489891212642e655b38cba55c2971d2fb26e90bae01892e285d30bac19b82e88eb31b7c3ac55b181fe508a254c059095137663229309108e3762ad7c4332b05509e8ee9426a73f19049cf5047888a411aad6c68310ae1b627c6ce991f1a06ec7c155ab8dc61a2c3b455a98cde210435855a7855e05aaad2c00b24154e0e9c18198ab47123c39955a1904a18f28e9c65323a54dbe329803d26dd474e01e91d2a6df4bb4157936ea52b19fc033917f252a0662acfc03d0ca649ca949c01b2525474e1e291d324e555b621e956cab3b1ccc0628734a79f45fc93a93cf2609566e32283c4ab33109cab65593884e564aacbd1ed111956568ec888cab27123c90b558d80925632ac8c05129d1563e4f587ceaaf320bc188535f917e4d7a3cac7950d0e55e2ac6c66104660612990c68326414d0642c9340ab171e5432a8736ab131e5432a93f6ab0f1a243b554e9844e53a2a0bc665282d561632d879903ba1b5a9f8c79903ce4fc2ac1c03f0131560601f80c8aaff01dc17c81aaaafb505c0c382c50a6155ee32081bb0d5d4fae03d93eaaaf3195436b55658cbe011421f9564a6231b8c98847d58faa22528fbd1f70e6954e60269538a637197c98d55778c661ceaabac04f0e794c6e247931aaae7016c1f155718dc64a32ab7c3b707721152ab6c65f2ac955ae33788450d6155a60bc8234aacf197c21d9565891e0f6aab1c7e111295586315873aaabf095c30f555d8882218c36c555ba4f60f12aacc78d09e9217632b885d0da5555e34381aeaaab10b421581f0935b177c1b689aca4db1a4c03d926caaa71c54390863caaa3197c32e852caa9f174ca56554d8bee208c094856aaa970e64aa4c9351291551e44095458dd21732aa1c1130fd214caaa0c121024e009aa9fc4ed0e4a1784282858d07965494296860724b154f62828570aa7714142c6852eaa730b3ca8c5537840e09baa9ac3b70776127aa99c5d1299154c638f87130c7954be3ed87ed0c79458e2f3945b247a1802384c08701e91bee38486fb22c545f60fd80d922f954b622c84510d0a47ba4c8c8c7132145f61be875722f954ae39284a6a8b70deca2d55298c0a03c4a93c8ed1361549635a83e5089d548e2e385c30ad5546e13e951aaa43440c78383ff222d4c6e3c4931aaa3f10442078f18aa3b441c77d841d2221546e0cf826ca2c7458c35750538dca119280ecebf20a606ec80e55198cca0622a8bc38f2a2b206c138c5f5115d09b6138834b04d926be2e8947d135d544e0cf830caa231d8ca83550f8fea22baa86c7052a171314a6255098be2541e1c788b0aa0b286c45155038eae0932a6dc7c506c61c0c4448a0d141e24b448c94daaa030e5ca7fd15d114553f62ed91dea2f31d5c8bc88a6a9f71a440d654f98ba62542a7bc1fb13f553d62868106a9e702ec7b254f186d2477aa77c073035553b635290c6a9d717d492554e98cc20612493c24d124e12e2a73c5d5111906860d081a7065550de3da9436a9cb212ca3388a2a40b034c90254e3a052432ca70c6610305537e40e88aea9bb11fc2d685fca9b7058410994d9867a0ac2a2dc5e728b5535e0fd8214a9ab058415854d38e16175444754d18baa26baa67c8cb12ed533619b82b0a9971b340fb54c988ba11faa63c7e3112953161bb8749236b17b48da54c3834e4ad2a60c8bd131152fe39187170c7952f61bb94938bd6524aa5dc3771145525e2f69496a973515c2a554b78e962812a3fc36f28fd52d63a588a4a9670a6c16a54b18b861292a57d1a1111552b61cb9167111952ae2ed8894a953514c23c52a585ce4a9445154a788ba11e2a52c6a51099528e0c582e4a8ff176ca3f54a18cc60f6aa4fc68d035952768b488a4a93714240835065836e4192a4cc8cb1401525e3a488a4a92b45ac44554938ffa228aa48c661030d523e3528784a91b05bc169548b8a0a15a2a44c18d05c9521e22e84b8a90b1d2c8da548389be2812a40c923126d51fe39391dea8fb28444bf85fca36b46d4452547b8d1e0fb2a3cc97d096551de2f6845d28e151d63ab88a4a8e728648b58950a8e322944be84b8a8df1414296546d869608da9a7c5ed28b94be697c8689269d51ae3858c70a8d3212ca33c8c51435519628985cca8c70f7c2a75461901e228aa2fc11d05cd51761bd945b8ffe228aa2cd1bd0d021b5a493c9271301515e4c98a1ea8ab1a3c9cd545392da2842a28c6650305513e23285cca89b283c4b9847ea89714c42969449809e4992a1ac04d2869511e0268180a88b1fd41855443833e09a2a20c65b030550fe0c181810c42) (q (ReplayFast.packedGroup 6 0x5c547ce96d519155c7615d83549f3b349cb8a97231f395b5e043971cabe307e412652a9a6264aa27ceceef011232547ce8ff302865c7a7cec11d026232ac694c58d21d9349eb6b9715013a053414297231a4e5c946948f9d1a5601ac987829d025601142ca95429f3b02741428d272e4a34a4af88d2d0e963e7403497289f3b596c7ce5729813a4d14b944f9d8eda3e72b94cff31f8604bcb93c59b21d95c9635290f10896134c8735723831a41baaf8c36b10fa17e4a188499235a01a404a933f268a004c0bc95f105ae19743d6937cadaf5c54b6b5721a68a1fa40bc82d6adaf5b5cb8fc0d91f215b5e04e83f7041a01a404a8179008a40c44cd90d69a570dac0358d2b012945deb6b917728e93a863ab80d91d4148861b592211a5705e4695538780d24e1ab8ec18d1d8d5c6e2bf90ecae331d2c3b690f4a39b1a5c8e6571780d604aab8ac28102995c4eb4394212ca61262b88c93505d15c3e1b58ee100da55a6ab4809493c303cc3c188ed13c15c3603b9200ae170e041d557098d0e09aab83c06b00d205229bfc06b26fd55a699f956899d733acb5ed6bd1ddd5c161c183aaae070054064570187ee1ac2b7fc1f703de01b49555413807a504ab7ec93111e55bee1c9814cadf33b84b1b9066adef0274b7856f58bd652d2b79c11709315bc60438ee0addf0e348c555df8e46577ab76c09d1dc15bae08b8148adaf1d5cb6b56e9904604a418556e786ba0ddc1cd894522d251d2406c807101a4ece45b93b2adcb002c0d556e3813a3bbab5dc7f52d755b8614982d0adbf53ec8f481ab00ee15b2b6ec18d023a0ba2b6dcec303723c62b6cc4cd01e55b5e06c824eadab021c77756c785361f9c8c7887f2d8d34ae02082d0920324043e749f18bf20e444f84ceb99d634aab69c34f05b15b461ae888aad9f20bc45956cda2fa2fb2b65c7272b755b267a480e51f1d090e12188a0ad8f0a6c8c78387110257cab62d34d04d95b0e38a93f8abe30dacaf882d0ad83039477756bf82de0a0c11c56bdac6e41bab5dc5ed11454ebe068875b275d5ae64b89610ad6f1fd445956b5a33602f2b43c38f0ece09ac348961e93e327c4b43961ead670e44b58c5f9293e27c4b0f56af869608f2b56c725249157ee0fd95fa99d732dc0c68ceaa8eb17b4a3a56ab87be15ec85356a98da221bab53c8e912960e52b52c5bb0b8e129ab3ac15d2ce95a8e2dc94b0ad43220410283548fcf0dac0bd87e705a50b7e16f8248ad3f59ac079569d8e0607ec109569b8fea50c2b4cc4cd07be12d2121c33d04860b92b4bc29d231559fe070967ead2b5344a299612ad274ea40a4569181a612627a2c70b01763d12b47c077035d5a360718498ac931b040bd9648ad170f2c25156138baa1c2cb0956898dc608da4f8c1b313e201cc24c53438c424d0ab43cf8113e201dc0a45685823a04e2b41c29311993dce1a783451ee55a0626980f2ac571154b158456acff037c013567d853e1ee29afd35f277559ee16982d5009a0612b3cc373073559de47b894caceb0a74013567386d6462c8d6829f0c7959c62ee83cb2bf214b2b37c3552cca1732b36c5d518a558664169618acd723244a6566980920b62b33c26b2ca609bab32c46108c6082ab31c20704e5598602584589ee746b47b98354acbf0a4c1a782e5031609cab2ec0492799596e06c8cd8acb301d422a565780e64c5ab2ac18b0381594e039895aaca3021c079564f8d961e8ab26c29f06a9592e1db83b9089d59261e887f10cd1591e3128621107159161aa91ad040a18f2b21c07713e159060438cb4ac7f4c3c24c563d803a04aab1dc7b30c7958e622c844f00de47bab1bc06d035558d60348498ac67039c7a4519584020dac8ca8234ac6313dcb17c4d3217558b61e5849eac570f3427b56298156082ab13d4312b0e0342b12c1790471588e1b582372c430ad41aa561f8bf222aab0ec7670c79586eaf5888cac33209c31e5617848a0702b0ac0d9098e03cab09c0bb2c23131ca6455e38e16578ab07c20527f1583608487bb2beb166cafa51a186e64682b05c4d32c0a1e0291cc5f9247158262698780ac0f2074a1856058e7e0342b01c73f2bf5284e1ae94d113f6284c19c894eac030e241aa55ff850605bcadc82d0abfb0e34139505580924152afdc0d90499464e38084df2326539aafcc5c7093d539e38094e682ef05dc0fb55f7879a19a2afac3cb0a6557ce31e882103520c22af8c34f047957be15d823cabdb463c14755eb942657a6465839cabcf08e411e8201051d5796043813a9043205c410863cabc702ec10a451f8536147aaf0c16f03ed577e1b5827902f657761008236abb302ec38455c58eba1d8431e4223838e088a91fc875247d55ee2f095d8a3530e048d44dd9883e3762aa7c6732af54f861ae954e9417194c9f041cb8396282a4cfc40f133d52d61be94b4ab5309e4ae2539f8cda4e7aad3c6432b51557632895a6aa67130ca99517d8bda45f2a95c5e12a55523632c955ca81b0daca4653fb8cb24fea986c0592819266e01e930c90f300ec9ba487790f2266a281c3b50a051eae43b87aa8dc321e437040fb827e03ea051c1410145536613a94d8a8c30deca3055bb86da56eaad7c06f2b5d4ff601e93fc8f2b07443ca543980ce50e2992c6852649576e20a9308a9a70d8ca6952d387724b4a4ddc0651375) (ReplayFast.packedGroup 6 0xbb60c582ecaf031b2427c564d90fe5932bbfc04700920b5abbecc6918521ffc6365779aef209babbdd2bb018e005410395372ef309a4346895aaecb0db4a6349ed8bba27b2a0dd765263d4ac69588bec815702aca0d5777810e2f52b6dd33f007e00540634e99adb63a6407280e91e815dd62f092490e325d02b75c0d32dd55a4608b9690aee71334786575d9076025a674c39d128a45a49a749199232053418f83130752300c6748c29031a2f52674c919070633a4833545f9006517aa2bd4570a8d5bd628685ccadd31b4404b55b7817656dab70c3892dd150a6b6b942905a1537e1c594deadaf0b4433282d4a5674acc07a567b80f204aab37c37d01b21d5c2f684c708ba249ab00c29b2c01578e2ea8701111d471682d84a6a2f30b4c330967aa2eb17b48bc4cb7810e32da647c1ef03ee01b48fd49fbacca0d5248cc9ad029a31ac0b68bed06c6300c0fd975d06ca323c633870305be21f41c285f913f6314c8ba829b2c0e0b4c16a835518d2057cb32969d1232283c44685cf2cde14542828c5d0afe03448a28661238945d6601816d191e0b7c6018c2906f22fb46358c6701a21cfc06c84d322e90b7e5f68c6b18ce1c0c1b181fb18da0df43a5838305be093448f892322d62874af1888c85bf1d2c439836303f6034cb6b916905be5bd4614975918b95b5e381891513b25b8216fc37d123a0b7a647c36518d621cc0b68bed06c6300c0fd975d2dae21f41c29753050e2f5406880d9010e1d6c647829b05aa0d54105801501564d1474d4c8f980630a41bc8c8e9f0b2fb4601917d18d9323e614838306ca300c1d58c8f050e2f54043818d1d3658dc7c254c186ee0e6a0c8c19303225302bb8c08702795dbe8b4947586fa51d2121c37922d224c4121893caedb163c8b8576b80d20252bb4c5f702915d9e2f491e1131612e42d8854aaebb5d740a6576580164aeaa81c37d01b2540abaec7ef2eb931f60438c7caebb05b4601975d18d62fb4633976381b2134c3a689daaec3177424f575f8d461e12baec36507065b5c43e91ad0bf2300c3dd816d2ea6492ca1882870e7e1d6c3c8875f0f1627246358bed17aa07ec06c8087258a314c25180b3014e03b41aa88e505362474614975b86f20932b70c9ef01ce1e02b6bcc032eb631b2647c38306ca0eac0a18287191e2f5461494ef031a5b5c1238ddf00d202549a2891f116a010cb70575b82da5b32af1c5a111494b161b194d3258a578abacc5f702520522babc68f106934b61bc837d1a595d563488834aea70e141d54c8f8536323cb96830aad871d6cb6157518b8216e4297574f8b9216fc297574d8bf2466aa07c681281d5d2e2639728ae931a444335739808e4a82b81c20104ea08da832d33f007e5c0a813c7a926bd405680a902720ca3b7280ad739037606f480a5747898e51daba2c5ed28e1270e4e889c2ae8701a40368268ae8321eca1880d10bf21a24b5a573f85025cf618f9704a8db51b41d5572f810e5cbab9dcee120ce06dc814573186d60ad4b9857399d7206e4762573787025cd613b83aaae6718bc31a8768ae53036407857158bee049c0a4570f86d61fb43968892acb71a1c36a5635802a06aaab4c7270f3945de3ff90d09f3f1d2c87a416d82da05327c1c18d1f0505b61c1816c9e5317d4a834ea18d2221b266ec3052c3d05b60b6814c99173bbc87390f1089602720b6c16d19ba322c18f8bd5063e09dc10080872e1d350637196229a7f021c7734d1787fa3bf266ec16d04ee0dac66e831f075533760b6820104ee09a40708cdd2de22f5266ec36b2ad1323e14d8306991705b413b8f2882db5bec645971502da33a466e8c8f06460c5469f8d1713e235043ff8ea122ee01cc0a485f701b23e7a8bbd2ab21a13a860d990d0991f33a466e937b191e0be47508d412e52587a674c31f06420c4c0d5807729de4decb1b818b13e205242fb917718fa33646748ced0ffe021c7925177a2ee32e46968d63010e0474757505f8112161c09d416d82da053241dc06b2c6905b6b8a8c8b107605b2671cee100d23e3a41dc31306420c7c5ea808710763b84034965b1f1d20ee5ea808720be3b84674806b00d2052424c85f719da338c41b87ff1075417e043818d2e5e01a47c1c0d91f053eb67708abb9f7a04b47f4416dae2a322c189831f15762f54614820d0552021c601818d2e5e40549a2809d012a3eb41fb8029008a417c329816d1206485443c572f831a3b12754c12f1d51526e3c6845095770dac0bc82b5058a0254b9796f1157638441aa949b252d5cbe0a1972eae63087c1aa572f9c220d5410e972bad923b827cfc8371f3d5c560a68c8b1e530dac1d54e999d323ca40758f8aadb73a6474480e71db15ace0438ed2a81f1a0c4594ea1831645da647d4ef2c6e527c6478cdd010e5acc7508d40a4435b6c7684d2786260532645d40f19160a6c69397152e564884b6a572d8d2201cc0d7572b98fa062c8bb8cb92862034418297299efe12628bbc37d22ed322e69397152c6e062cb5996d518fa322c65c837922ed5c9636a927d0d0622b2b90c68310695ade39f96b69a57139435187829a4f5c54693829b060e34acb6a8bd49f3b0df4a494d27829a5c546938c7d010e0a146738eef013a3e74b928ce89f3b33647778f9d2e523fcc034811d029217dc6714f9d80d65c849874d279a4e)))) (q (q (ReplayFast.packedGroup 6 0x5b3e1c596ceafb30dfc18c83aaafaf1efc3e3861eafab1a1431e57d3801a1cf2bacc7e111215ad600580e29f0b3e140a655b781a649261c497589f0b2fb409f8f8524920da443d8383235a0344a1886890bf21d6c2ef96b4a493043c60b8c0306be0e0c09f8f8506d221ec8d69775256207ec6338c5319da085448d88c901b256da696c7bb2f8533b637887052492314a66ccd2d19b20dec67657c38bbe2252b4ec6f12c07177ca78539980ce4e64a1c53a58da207d26efd443069e575265bc7b52f851eae2d98498827f04fc0a645b384ba0a3216fc5090a0e0a9a0b3c263015504fe6358bd5027e16cc5f687ab02ce300cbe982de950f11242cf42df821e305c63487c506c60b7c633925f28621c0c62e87f5111215fc4fc46e184f605022d9c13f2c0e2f543d5816718065f4c16f4191808654620b3c38302cd05060cf93a50282544a0b3c27b07560d0c1a28165abaa05060a19442827f2f545f6810f182e30a42d98363196e1eac4398383052a300c5438a8b03f60de4b018c6705be1c0c4f880d12862545439f87f518ba047417389331276245c8b588b52d3a16d42d4813f0282377c0b281670dc2223c3e08190ac070de41438df7116a247ca818c6d0bf2580c92545b3985232dcbea85b305be300abeac7ab2fa70a1c84d45b398062a1c54585b2af7f062c1714cb78f5632dabdac37b101e4a9ca304cb784f6426a3d5c10f182e32dc192831917da3e146018a87151630a42d9cc690f8a03641bc829503f60d8c43980d128621cfc3fa824d123e2484495916b116a24d415885b30b5204fc0a082e502ca059c3d5888f0df206428fbc65d23ed32de13d832506322fb465b80d12b861d94bdd8c6918ce1f1438190cf2f3e432a65bc10f182e0d8cbbe8c6d18525ed4634424f98d6093c84d827f196e043cbdd8bed18ce1c0cbdf97c9a9c243cab9ac1612f9132de1278cb706fe0d9cb9a48ed8cc223b217fc2ff04d15f4639f89a2af9f08048d597cd846e5ee602497198cb6061ab66c2a30fae4a6aa71c70329c5536e0de909691db010c0c3424f91da31ac65b810f1806305c63394db2c0e50c46348827049d536e633971918d9093e3e286a521ee5ee4878424b849e0ce4125541ba9b6319a817c6570daa18b43f94e9b8cb608e2476cc6b21360a1465b810f182e300c5448bed2eee0584b668c6d2c0e50c40688c69105a1e2c3ad87910f8a03644768c53205e128ca0d96db1d3540be95f89c9205d5f2e27683cb0de2128ab45c4ed2d155f26769904d204132de65b814cade750c406887f504ba5bcc173554baa96468abe3c7e50fae587265bccb7074e426abe2c7e510dd5f06378948eaf6b0decb5ec7c5269e590614a8a19143624ac49a88c505660b9c097884aa4ab010408a4cb797aa32dc0a64ceb86f6525a65bccb707020eac13b97bb021e5ddcbdf904d1ddd334e0289254996f334c65b8cea99a730a4bda97c119a61f14601818d20de5af4a7d81ad0d0e219cb205723a68a010400b811499a7043cb918cd2af87003c15357c1a1ee5ed6bda8bd4ae1709fcb8557b5821e5ed4a2897bb2f7f2fb4bdec16120615eee0878c16af6b5ed40a657b98cae1fcabdbc1f912795ed6b9b8bd5180630a4b91d72329de5c7abd9c0172d195ec6007801701295ebe3f2863ca96f137ca5b57ad847608dcbd5c04927c55ea600f801101911f4e1de83b70a591f36024804705a118563e986150f995e9e1bb9496af4b0d6c109561d8eca5872bbdc35b04293d0627b8d5d019a4ac47a04f4b89ee35747a556c185aa01341694d5d89a6131c6ae56699e9a5b047c856638042004c063561386da1fbc449410f935a043aa76c3d7022647ca9aac5dd094e171c29a4d5189a635429a0d6d700860b42971c3f727f9349e31786892cc6009a645c87d26aa0342087c10f029925de2d1854a81db03d425780ec92330f9422b48ed8176584c263897711da1c22087cd271232043c13d827f0752319cbbb8c6917aa1a942698c8a9a4f043c48c827b2eee043c1d4891904fe09ec63387e909a63bbc873809d0892112c4374ce391d21c22478c0d32ed1043e84d8d27021e053215bc3770bda0e648ae945c84c30d748b0416d8c6618ac41c410fa1360e8418f891904c20d3c15b82b9056a338cb898269028603840b682a9219e3ef48148fe90072194407b8fad2db602547a480452562428c23383c912b223c40874261a136338ca18891907420e9443e83550bf2492c131849907ea1a2413091ad2b864a1c18f816d25c659a4b648ee110764c3c9a2804305b14b8e0b682c705925e7c96c89c90a72156c8338f8f215a40a47de90cb2146430402f867f007219341fd92e299c731ac84d831f064205b45f68c6917aa5ddcbbe8ce321a2319c38194ed219619549a05669aef6011cb344ce39dc25b6c04e8f49256213b4bbe90bb21a2039c2ee83cb106e338c9a2953aaf47163428297a1879647caa61c125298535462668d50af3f197439a4a01909624ec500579d82fe0b5aba4c6b32e915e6e1ae85ed2f33457c452579782b6056413557958bea22ca84cd0992042083c79e56d785a25b5c0c257938cc21cd2bc8c73f113d5e3e40788a6a50f220494351b58e92134c8da578d8a0a1634bc5c5dd079614b2bc4c125023e009abc3d77900ee09a2bc2c38106ca0eaabc1c1432a35) (q (ReplayFast.packedGroup 6 0x46b41aa97232ac60a841779067238609a48de80df01c25cccb18927d004e431c06281bb046a010c770572384ee3844100836707020d54c2c810f19b258c4bbb97231dc2042404e859b05be5e82673d85330b20ea4673585b83723c1aa0dc367114d33f62fb92ea998f043ca0d839330b6331c1ad8cfcb0b7506c1ac916118cd5eeea2894e1259a4afca239354a8375eecc2d8c3930a6506c5f6572387523b84b918fbca83704fc087816128360da4a719029075240c2a0dc13f18d2506c635585b98722fb4c298c6730aa093aa71d45129c2224a127c13f02c2043c12783a929c631aac2cc24f027d615e1b48cd986fe3362c2ac369114d614e0da813eb0571c0cc1558519f1e613e1229066b09b0ca484d42b386b20acac25c39d128a45a4bd34ce78eda339c866582185426082c24c14304e5611e1ae9482b08b0d74446584388de3512c20d56503e160d640a9834b07f050c2b6583daabe49cac1dc8150a16159ac1cc7bb10c960de40a881f297d60d640f9552a4ff1a3c93f58338fea212ac18c4d901e95fee31097fab05f161c09e582d83f60d7c45a582b8f8a2222c14c7572fe9609e3108661191d60962cd84f2b04718b42aa5821863a5752c0fc109056560762ca91cab0371bc422d815eb03307a484d55b586de56d2c0ad6792a920ba2bf5c29506e659e4aa482e4af6705c4c0a47d586de1f52af1c36f06a9568618e8308a4df13e485d51bb82e608e20afc5dd094e057c2524a07846a1b8c500c6610e651d1e3a386990f0524b605684648b5f0e4443e91ad0b5e477a121c01d002e038a09fc13f0299057e1e584f8827f090c09f810f02be2f5413b8201070a0d9c43e980b235a0d54a3882012d0e0344a1887650f6a18f415386dd02e6007400780c90469057e0af8243027e223e2ef8367070a21f48d694f10b5f1c6cba0415f97aa090c09f83670502604cbf58c69021e305c614829518060de4635836110e61f141c2887d0bf228040af8c532cda24b492598190e7e07e406c85af1252281c44782b08b5f478449e85af2fe9464e1268927123e16bc45a492d86c221cc63487c5041a319c38084df2bc646ec5038a0d141e464c0fc893d125a25cc35185b50562266c23c415f86ce0a042fc981318d2043c60b829518060de463583610f8a2a24546926f24961d7c39494310eb608e40af8173056218f449488251262517c62e526f821e305c6358c690f8a568219fc24d1bee0cfa8ddc361237608ec49686f1141a49baad0c0d12862433c34487ad0ed6188c3f94a0193e20d9c14085f918d6300c5448a8d3026043c0598a0118a65ecc925875f303250c43ad8203043a0324ac095a0af6731a40878c1706c21f1463384df2bc62814507906711d209140784a0186ce0a044f885f93026305c6148c0318d62a2443e80c501862804ba9924b0ebe6064a1897b30eb608742fc887d0bba606cb1785050a0e20e2b17c5dd0b9a122c29a4a0198d20a541bc87c518ce58bc62e857f10062804a2f562f8bba14142e684872c5d223e447815f0de208e2ad0c00f001607c4b4686c32b4204aac0cc5f924961d6ca18875f06ce0e1443e91ad05020d54c0c94710e464df2c0dd2d90f5a27243f9953b0d865d740f857b3822a1cf4bd956858afe5a129bec5f928621ed49be5819a35a0d5411b94710f6a05cc31e5817808e0452c0ac0c50469604e1c297de8f6f1edc28682a6848731b41218bd4b0230a8c184579984ea067c1c391c2af1f0ddcbcc52a786f65e3c407811d254d5ba6b7481ec8487090c0a65809828e1732bf7cf0d1f9204b4801577d90fe0a941aa54718c7200941534ced803a003c0644243827e090c1c082750402043c60b980918d2602c614977d06f60a54b5e8c6b2fe2319cbf78c5309be17b4675874908ba286ca38893501a633b2b5ec37b06c25af2c07c727301b177c8ef580b86ce09d4bec580986ce5f82c03c35929815e3e2f5978eb00b1ff442558038d9e1e72c00c36129cd5ffe4e1870eaffb055c0ac81eeaff7188c3b857f9847608143b8424384860532bfbd22d10d9558e1c1832b0755336618d83aa914f177cab1424397aa04fc1b383830502090cbef97eb19b2300c636977d01b21d5c2f688a7143a231cbfa95b518a55fd622e84c709715fce3dd8892afe31c9cb0157ef86ce56d2bf6c171018a08e2bf5c13f06ce5fa614097d899cf1d5c3a48ce68487043c1218c16af6b0474bda4243827e0a041c1836707565f641928cd918d6300c6368c2918d25df443983610f8a0a54b2088a30b4216bc4458243140d5f9e3928890827f04fc5f6539987624e62bf2c4d309655f763ba884891d723ac1ce57b7a9464c9aa95c3b70776598ca9554a38bc25f727c2c4f71eb5342e27686cf0f4904fe09f814c99fb33f48b08d0a99db528c134492f8e92227a09fcf85070204fc1b4810f17aa2a345448c1704f65f84bec835f18520a5467695c32d5a31b4bbe92b118a617b4263845d2c061bc4389871f125e34b415982b10212057c2ef88950fb24964ae286b703461e8c0f884f32aca10cca9d88370d2924be1bd8875125224bc8b4893112e6229c172847f0e7e062c2d497b704d53d063d6883499db30a45448c6719da3d04bba97e506f631b2bf2ca892eea46d463657e38de253c2bf0c38104f65f7e19283aaafbb1cacbedc7df1121) (ReplayFast.packedGroup 6 0x474425854b132627fac38c3933051501634283ec8b035014c658580a4a34944a604581b12a620439296b11692160459a866b2c262ce43b998c70ba2173c4489131226e148429298710946441c7e484630c9600ec1e480c723ba00fc02489c11e1a41240b08b330d6e44d420b92c68b03289c51598950b026202c65d8952b6a62022c0c5810aee2cfca9f8b42a80b631cc4098950e4a173c5158a27280a632c29083cb167e1f845a485812261632ec4085cf2fce6252c64d23d0c09631e5138a2b312a62042e784bf318e133c2648b47167e1c941e59405b0e2128c30385c708c6496429a91a72809631ec4a9881318e1c942678b46b18f631c25f98953102133c2648b47167e0f2c35a987108a6128c231803f2b6a031ac63c4bf144e28acc4a98810b9e133c2648b47167e1c94a9f83cb0946181cc63868b24b247bc8d398acb18f1c9425196ad06de62b48f786850f35631639587eb1131630e1ac8398b183178c2bb8600b17f01ccaab50a186fa418a84ed0a1082e102c84e46e186321b82ab4c2852ad11f7e1b787deacdb174cb36555d80725572483c067120d40ae038902a84230d7c10852578d76495aacbc5d32b2d52762f3949d0c0162f62ac98aeb0ff0ee40ac987eb1773bd42078f0eb1730d8c44558b78ba62a8ac5aced9036e4182c59c5232ec162c629082d4b15f01e41f958ad802a002c06358ab8d2618f25d0c5830af22e82c54c3050acd629e0de81b720fd428685083ff2151621ec428ef5310e3c3ac52cedd1daa0ff476b58a38b8e16f4298581fb03e287aaded5bd0c055276a4e89a4b1431814c4fd251073962260ab9888b13b114c1db83cd0c79626e80a82bf1c0635e4c4cc1bb1bb9625e1bb923eb12b174c5a55893869e0a6cb3356d7801e0a7408896d6974f160c5d352ff8a124bfa5d3c585174d62062e88b40b0fb023409d586d811204eac32c29f30c92e465c8986d30fa62025c8cba71756458c5c85891882e4402c47ca3909aa28d2c46ccc10b023272c45c3bd0c7218bc41a8570b10b621488483ff223962260ad8236b10f0ff477f58858816105c87d588386ba5302c40cbb509aa2eaac3fc6932aa561f626a987ba2c62e4ac3cc6570cb60b4ac36d86d174d61de1bb9488b0eb476444558738ffe309aadfd1631675418e2f395bea04b409483181b71db561c62f0849eaaef1894abb586f8366159ac30c15730c161b626a8bb0a5ff0a7497f586b8ba62f6ac34c6290c6e1ceaab0c6212ac1519690b94648f9b1f3406458678ba6174462c58658fba4a6ac31c5d30ba22ecaa32c52f059e14b25dbc585176d147628e9464ac8b0dacb22586182b207b2c08d115225a102c782562186920d0416c53c58716209cc08501b86b60d745f9501780de4f4a15fc2bf2c413b2e43e829b27893b1e8788ecb037206f47634ecb9d7606ec80b4ebdb0c23af40dc81bd1d953af675e81bb203561868258f0f036e420ac2fc5850b063262c2ec66d0d5d61661a7834505b1614e82e8ed30376425ab69c65b0cae4a8411c8237008e5b4ac14c5fb0299607e4bf8602a95f0634834548986ba52ba7a1cf43041e40927f3c37929113ee67f38edb025a3ee2bd7c97f0c095dde2c2884c9f67425476981331f655dd62c1808909c61082b4fd69f07395d7e2f18546ac7b0054b1e57598c7218bc41c57258fae5ebab91c4d72ebd5c4e1bb96b5a2be524a645c39119155ac62ef9758a5534aa40a4424983f60922b1dd05b29c24b34251563182c240a2b15c5df24b22252aa5c7bb303d0bbe1aa82ef04d151c633287f2a8cf0c6418f82a6a6fb19840c452a9849e0d52758c1fb28653a963bd90ba9aa30e44b03951502550c0617e8328849f0c041274c7d86e6552a447d3e3030e1984449413f807e4a72055c0ab029903fe00696b4815703fc4478c7d070a02ac1b383ab027e06d4087943101a2558c17894672d42561a65bc65b2e4903fe4478c7d070a02ac1b383ab027e06d4087887d06365454a1880d1235a206442d8859255232dcac382012e260d5413494711872093c070932701fe5ec48f7962b010e13e46a88ea51e0a04bc7584cb78c465a8465b8186a553223c055836718fa0e141d5943110b2206443e91ad2a2a0c6c09f81b5021e4aa41008237046a5c4c1aa826928e230e49be800f0e5e4a72954cc7d01a20d9c1c281b52d62405441d97b12e2e4aa424c488f911e0532958c5f51161223e1d4888e9e97466cb1d85cc911f053463e813f036a02ac44798588fbf1cb43ef8892815702ac0a64c8b90fa46b4bba424f820630e2055c24f06d231f443e8385235a5dd406692b1021e04fc0da80ab1916229cab14c8b87523d2a055c0d128620e1464583ab28ce02aa645c5f901a250c4145825d19160c040a44c398f6a0a9a127d6fb1872043c60b813f036a319c1278beca8cf21f417882fd06aa098c24c40ab90fa0bc417e835501561262a0dc5ed01b260a26aed467109931f663e8c6c99cf06ec8334cc786b2458263ec14d198e339c63398532b6a0d9ca0d8c7d04ee58c263ec13f1aba31a435283a9218e1b6cbbb8c7d0e965c8c866577787523b8422590bb09be314a6aec13f1aba43c43528c689abb357463e874b21ea5c8e132927d0cae224a6aeceef013a112c6ae90e699cf319c663836730a6043c09f8ce704020e0413b98591c22))) (q (ReplayFast.packedGroup 6 0x11c487990331e99186621c93be8c2b19fc94844fb90b2435c42b90ed0d060fdc6aa44d583d2471a114d10707f6446a0b1c85710b243b40b1865910b2632a10cc677116d063e6b28163831e1b1c32a86c502c65ac464d416390b2196c818885110b2196c32c818f0432058c0b0818f09aa1b1c32c86550d8a18fc42c8851107e43dc86b90f321364dd44ab895913a227ac3e586190e2211bc87393f30fbe2e8a10cc63f107e43dc86b9031007a185445f9374831f13ec32c86550cb618fc42c8d0310ae214442c86c50cb6195432c84d509f6342467d835d0c7e1fd410c818f21ae43dc879903106ee0ebc3e087010de605441cb93fd128a254c8b488b70e8a228210cd0d721e640c4380870323a5063e10c84fb0d06214442c86c50cb6195432c86c70c7e426c86b90f721e640c41d787c10e021bcc0a893fd12a622dc575906f031e08a429c881a95d7594c9a694fb1f22437c12d84b121e908a60db867f1dde464486f421989f6215c42888590d8a196c35f86550cb21b1c26a8d0919f618a431387f5104620741c48d0115d6426c87b90f31c4e40c43808703055e35246648fc3319e1774253852d008e0864114828f0b820404b3f92a895d71fd442888590c7e1b1432d86550cb213ec42b84d51a1233ec411881d1a020d741bb8d1b15d62bbc1cb90d721ee43cc81889450f821c04379916927fa22844a98745116d346e42b885110b21b1432d86550cb2135427d8d0919f61fd465e4d019a0e32f46804cfb99f643dc87990310e020abc69a8fc3319e177429684a70202605a684c2a90c7e340e86b90f320621c04381803d2ab5206e40d8823103a353a40dcd191036347a65ec3770bd653fcc414ba980da4d6a27dc8570cb213ecaa188590d8a1afc36390ed21ae31241fd841521be3bbc037809a89f7215c4288659319e1afc36284fb1a06216432a86c721da435c20683fb082a43cc87390df197a3bbcad78d091333177425344fb90ae214442c86c50cb61afc32a86590d8e1354b588ba91aca325c69b90f7319e43b41b087f521ae43cc4428d3f2062058c9768959133213eca368d1b103a355ca37c3770bd6540227dc7f5107e13ec2c485e7303e52eaa36c37306c2359e1cb8945126204748d14d6590ae216432c86c521ae1a0c8768d5587f61054777939b21bd32f623b8eef21ce437cad78f4c97531b1c32c86bf0d8a216442888571aaa32f40468ba9013a3ba25d4c5830afa359ca378d6489ab215c42c84d521d913862eb852c89ab216436286590d8e1384428865509aa6334c638ba39752021cb714b6582c2408226acb6509c2196435f86c510b2214442b8ba309a934fe25f9761081a610a26ac4d521d913ee6ab881b1a95135626a98cb1a9615e40a5946c89ab141429685d70bba51b427d84d51a7e160c8984d3f9a7e2e92c67c5c70b7a14b2c64c5d70a5a56f62e0861289ab56f45d284d5175d56f627184dd1a8951b60558bb897471b1c362809c96cb195442c90f310ae1a0c42c86230d7e635442886c50cb6195432c86c709c22d94c684ba18bce56f25bac5dd0a592d9604e8b753196027438196d516c92dd604e98cd16ea2e8c5d084e71f3f13e48734ba1b1922e825bad46d04ee633c3b596d516ea3e7c5d54ba381562e8ac6ad8d109c21b1c32c86c510b2635404e98cd0e025b545cf527ba4f60f22c6ac65510b243cac69c8232699634642c885721d913860a584e0a8db0d9ca3658cf86ce0e1492783ab04ee1daac66c09d31973bbc20a90d689c3215c42888590d8a1afc32a86590d8e632c27090ed319a1774296850517a615d45e758cd81562d5a656c09d1e25138665698cd192e32cc2c198cd192e138465984d5319d6336c6684e1992232842c18ca31922328427098cf89f644c2656ccad192e3244c66c70121e532b604e8cad16aa0224789857d28de327a656d8cd221a32b438084d709ea4412c66d8cd082a1034c678701195b15f42eb852d0a0a32b2c67c09d09ea3c22c66c09d1e2663340448b58b19b1c0426b84f5225d51be2eb946eb1971b1c4288655318e2f6a97ac5d925ea184ac64c5dd28dd631e1b48892a2e3175c2c59170b12b5544399888126d1620614a97b4a4a70d7492995c8af6f133c3a4915b298b1e0496ac9dd13551606c4a988125aa2d243f091a7166a160459e96ad298a2d1ab56c7252d6153161ad94c522c22d32a62d895144e28acc4094a325aa2d22a51d6b128621c64bdb52d58b022cf41ce98c7129a25fc920c5850c09264e4c983988b036254c4083690b02322c5a64581b102625491c9855169216042fd92410a0a528c3fa87ff167613e42c6812925a9528ec4a988124722d1c8d78a1b118a4904282989530aa2d24c4092390b9e16042fd84f90796163429687bb0b0a212a920d89530aa2d24c409239168e631c2d08b430aee1ff4c64892ea4730da4b564993af5e25322c0d8c7312a62042c0899316921f848d38b4730aa2cf45138a2b114e5ac4a5190bb06860d043788719051a53145a69327248258744564993b0e22cf4c4a83690b022d1cc638a27145662042e794f1112a1c6492c8993167e1a8c89a86810d0644e4923874d169a48e459b4993b102631cc4a95b5135a264c59c8b35166658ec0b090489327631c873989506d2173c44a87bb0b46168418c8b3b0b0a44c42c68b431006) (q (ReplayFast.packedGroup 6 0x1ca43f48cba800b335c6be8f910d1636242e283b902ae16fc44085cb0cce49fc6c683f7242e119cbd58cd30552416c10698e11b0a24fc30d861d000a360420c87791b0614846c588410f9e27a44e8870f26c9001649f861d19ae35f47c8868b1b1217141dc81570b7e22042e5866724fe3634c558d7707ee19acbd58cd30552416cc708d8506a60d1c43e959313c6336c11d89cd13a6273ca7f917f13d6270400286a90f9e35ec1638d8a800b00149b986ad0ffe2afa49fc15719ae35f433398ab1aee054c7c8868b1b1217141dc85bf1102172c93f8d8d0cd65eac1fb905b00a263846c28353068e4f4c6c0959313c6336c11d8d8713a21b7c49f87a91b16505c6bd53d382a63e4433597ab19a60aa420c8d830a42362c42087a90f9e279445b86df26cb361cac88d7899b73e443458d89242e119cbd5905b041a199cc708d8506a60d1cac989e30476361ca7f933699af0ee444083530b9621fc2e2834d0b7e21f41a88157075e638c322841731d262ac93f863d0cd61a2c9e9805500f201d403783eb1ae60c441398d6f1aee36346c482e1048a054c66b8cdb033a1d3c4029364a7a7638c20b83f71b225eac9e958e9b1c6103c209841707ee5eac9ea90171b014f5633286610c4219141d7834d06a20b6c9ea805500f201ec0378d731aee360c6c38d8b1ade19ccb718d890dbe0914c738d8d31aa0c1ca3658e782a61ea4170861f12220672c72d7ab0135638e73a98e182ae196cac156e3910221f434596e331bf1e443b4546d90fe21f4347946cb1bb00c46d658ab910221fc1dc98aab1b70ee472758d98dee000c4da58b18a4662c2ad1c88110f63814ad18dfeb1af21fc43e86911065635643f887d10b6632ac68c87f10fa5d5ac66c3fd27755e4e43f887b2f25632e34785571065610e4239266a08f3e4482386431c11607e322981e9c9739244208e4aa08f37fc20e90470d5d607e20b9314a85701441a983472855606632086431cf23964ac98e48afab21fc43d82c710c251c2bd5ce2703b23842bc9c2c728e15b8e4408353069a21f4345942d04d21dc2a15d42b2ace08eaaedc87f10fa20cc41a853905ba4a7aad7c7fd1d0d561657c87ff15b94a7e94f8614ab07220443f83b92fa94abe0248225255d531e3cb94c6a38f00ac0168d9499c321048e385211c41337e670874919bd556e23b83c4aa87379c6f18de52b2637b2a63c88110f6531aa7fc88110f61dcc3ba8d87298f089cbc9546d8aae20f29fdc40b082e38a29f9c6410eea1ab29edc7491d014efe72f840b1b054ed672793839c7a0ffc6c85371a6e2360c72183ff1c5d4dc69b88d7d081238a29b8c3fb082a35fa948c9eb121949ee2ac943ca4a7220443e868b0ee1471e4228e18a08f1de46fe90338d16381a7c8c88110fe055c1db86670c793ac67228e3107fe3612712c6450c8638da711c1df0139359627780cd0f223d226aac66322e13526190970a9a7f136c38095969a6f34dc5de870b175d34de3828703176534d6340868d03e1346e33986b09a13214495c4d038bba4ed429a4d01858a4b3267dc67327050bfe1a782fe99930ddc2e9925297471d2c91f4aef8e521e8246ac3630e06565a467c36d0bb6531a45fc385115d215e329927a90371124ac147a7858e5eaa181c36b23165a843b542ad855a0c0c78145618ac251ea388c2dd260913ee27d8711223e101489847118812106c88d44fb9e263c342008f02845308a488d90ff081a447a181d0ff082a447a156c2ad1e260ffc88642ad87f6102477d4229845244341fc913084530f74200822883a3063c42c868310ae43b415681d106063bbc82390df0802439c26a909a86070fdc20490df26c60c0a0e8c859055a07447778445303202720e8c85710b243b418182ad10b2074486f842b26c5074642c81d109f641ba0e8c859060a074484d44fb855a216434184fb11a2233c47e917f0e223d34a0390e7095a12ac7c890f500e240e484d471190b2426c15688590d061c440da93fb1036439a388d4390482050c7c884ad0962439c87a843d262256148798169206113ee40d90e7213613ec3884619844a416a27dd40727f63d340da9370855b216484d885910ae43b430c8eef055a0c0e0988ff285770894b2e42ad90b20aec87390d710ae43b442890f70c323bbcaed895d04ae23544a9917f09f6063c15683f508a10ab6341936321be0ab436b878f095643d2156c05b0062193c7128e23036a07740e8808f206241bc074899b02d64c14a1c835f055a12ac1bc8eb08577216486b885721da214487b86191dde576c4ae825711aa00c427d864f031e1a0c3cc82bb0dae56140da81d12062266caae816b20de08347e182a900b2023c0988ff31406050cb3442bb90b2435c42b90ed10a243dc30c8eef2bb6254c93a84fb031e20fc21886d121be0aec30a906f02620c147f942bb9dde016c3cc95db12b227ac4a9917f0c9e389c34185390a7a3fcc182906f0cfe22fc8188aef009a061c0c282a905960aec10b87cf06aa1e9c181839110792bbe7778aeb82663f0a45fc1b713364f6c0cc461989f6214442c885721da435c87b818f0d06426c30c90e709ab112c26a46198c3214e48c890df0a7a3fcc8c890df103712b4388c1431f2118660f4864f0c32437c38883c112a649d430a906f060a01b47f99345025e3f0a388c46708de) (ReplayFast.packedGroup 6 0x389c58a82c50cc2511c6d282251c093386322864f1ce128960268cdb0cb65eac512958d20aa381266dc65b000a5eac440887f10fa055c2378c91156e32a42cd858d0c7a329464f86832b5d32fe11292ce964b000c72e4b21806e556a579d58d1b552896bd58da529d236624f4d7ab08de11c46e2958d1b29279e365964a8007000c2b997ab13d2000c2b985bf0b9214b215dc0432f560252001ce2700060aec74347cb90fe21f434882fb10690aee73597d50b7e172429a885b05760014bd5887f10fa2c5416294470c7e1884330832b10660bec29c91eb0f9638c46c28e6d1bd600c430a89611c06477411283c508ee368a3e5cd911bea06ecaed42eb997e1aba001c2bb07ba389c4f38003164a1152001c9e71c4e000c3b9867b05760ec400297ab2faa112471e82eb1b0a362c32288410d5627044df91dd24ea63344dd8d711ae61f2c58a42eb800638f415d8e750cf6001432282eb1449279e71380031cd6279c71e4a258ee6001457986aa93cf289415d877319b65eac59097d50cf60ec42df85c90f962c5429a47cb8c8a0014bd586210cc250843e58d8b1cf237c498a91c92a9d1f2e32287a910821aac4e091dd13ce607c9ba83c10f9663646c34cdb9cea001433d97ab0c8a2bcc35589c1137e477493a89bb303e02746b94b258b7e172404f852c9643010c224830e8007000c15d8e751cd63a0471e8af31c222c8473d887d237a191400297ab164a41546d584772b36254c8ee9275138226ec9618dd519b63384b868df499c306ec9878d9099b7220443f801300864a3465fcd91165706ec6fa4b25af5600a401b8185044a36aa579caf310092c86a638e1080072894001877513ab27547084003800618845128e6b15e619ec15d80052f56201471286ab1382389c8ee8b151d0a38f4c668dc6962b0134a004a25857639d2001cb1500062894579d7d51c4d2896bd5815710fe220431e8013030e0aec73a887d000a0ec433d82bb100a389451282a915e60b1473d94c71b7e37ec8138e08944b1dd45128b250b2a2bd2579cdf913ab531c73d4003857619840018e7b0eea39d2001c2bb0cca2014330863f0cf600140018e6d0d5626fc93a89bb0962373c0a18db680070aec33288050c7e19ec1d880052f561b7c0018e311c6e1aac3d489c1137e26d493a8153137612c46f18dcb1b665084b4782591bf1000e15d8b150cca201400280030b1e16346a948059cea1d664208e848007199431f8b1505760014bd58e750dbe19ec1d8887d0d5626fc93a89d5137612c400188b70f52374c6dc807115e620146ab8759197e11241208d8b035e06ec6f84af39a9655cc2248d8a800719ec35589c123ba000c5908af32b36167423384f6962b19ec3fa82bb07ba0ec400297ab0b8a172472f8e2f0ace191458a86610cca398473287750dbe1ea442086ab138226fc4da927502a62c844dd8de910d650846e64b158c8a0014440887f10fa055c31e8a251cc2531c7004a258eea1b7c5128b2b162a1ff440293b285770aec2238cd78b7e172429697ab13d3507cba749d39c7a4c2474242bb9c221e6415d84f48e1f1d343ab8d56800b0fdc3878005242e335a15dc6a92f56172c2df94c70576129a354d7ab0b9616fc250958d093d00163878005276a27a435497ab2806507c387800507ee3e44291868319b612444e988690db5336e6708d7f1c7e106c72149e98d52196c1fb97ab13d21b6c36c868113a65634b2e822519b6501c3d04ce199c236042008d8299c310142048e5099b71c3c66bc0052769274ebd585cb0b7e274c82d84a10f26129a4f4c6a90e1e0014bd585bf0b9227a4669937926e127a61a385bf06a217243f4853110c60b524e9c3530b960d1c2df8729094a1e6411d46a993a61c3c00297ab068e0d447588d851c8a334c2048405277e394c35485210a46504416a49d3800a1c3c4e989e919ae35fc20386111b05335e205841f0c22390a55fd3fb1afe0ff46be49e9800a1c3c4e997ab068e0d4455f8d7f080e0ff46c189e91af92afe002870f13a65eac1a38351082e102c20f8e291c8627a666986a90a42148c0a683a905a9274e9418d81081638fa49fc61d242d1c3e1fb97ab01391aa6bd5942b20b5186e0a99398800b0fdc30d80052f56405a350d8e11c051876bd585cb0b7e564430c84a48c37638c66b83f7083a107c30d86a10c3a1a9c0dd86a923fe378a354c3b907ba5eac44085cb0b8a16fc0ab805120b6199c6698f91242e0834c55927f05521a2c2338ddd2a8637846f98def282e4cdc6f889d30f52563a350c83f0d3a1a844208ce12f263a12350c5c50772055c2df88810b96199c93f8e868d3b20fc43f887d1c5e1a74c658e388d3b20fc4208e132f2638da30ec3b907ba5eac44085cb0b8a16fc0ab8e3d20b6199c6698f91242e0834c55927f055219ac34584670c3a1a7472b8e631cfe148473e87a90f9e27948bf92e507de374234ecf910cd6199cbd5869d0d5a4fcc3b995a32b2239ea34ed21708ce5eac82d820d138226fc4e7917f0d3a1a7e36f87750e1d1a76bd5869d1caa56446ff469d8b8a0ee40ab85bf1102172c333927f2b26455c73092e507de373a30ed5431bde1b7c3ba97ff27e5186e66b83dd1c7a5eac6699819058e148470c400599ae63841fb97ab1b0a35f482d8cd3242e001435086410c861a7434f8d871b16))))) (q (q (q (ReplayFast.packedGroup 6 0x116435480052f5621f4322926b12a647748bf89c1078632a43558a0113be1dccc2e46ab8c8a0f0c5928003000a1aac6f6867300b2346c9b982dd0ffe51b48ab46ab8c8a0f0c592800502ae62ac3328e792b4e455cc6a8e1c87872c9400189d3097e1aa400297ab001206ec3fb8e1d1bda0f0cc6a807b240239e48ab8e770cde21043bc86aa85772c94c70800313a612fc35480052f56324400487f71cda06ec8ff8dec80132c94c70800302ae380c70281bb0cc262ac6ee400380060024c708e4e80132c944e984bf0d52002415d8d870fee35e2175c2eb13d10aee15d8cd693bf0ee44e984bf0d52220443f81570cc21fdc819863c857701bc02197ab0575275673687f71c050026bd5800912af010c79342bb886e026a004c2bb0772274c00297ab110221fc0ab8d851b1235f4320868b08de18f43328d8b12ae27544ef8009138127566c286730cde35dc6c6807b24024c5c6fc49579082211c6c68d8331aa35ea15dc9d3000a5eac36f8777057636146be86410cda11bc6bc89d51ada4a644a9895723ba27444e0870d13be12bc6b78c951aee09649f54c959afa0ebc0a988b71af61ef41e18d8a93ab274c25f86a9255e12bc6b742bb80de0aea4e1d39f13861a7a4e9cb2531c639744e980031c9e329c6c849d3964a274c72e89d50c8232546508e80995706ec6554ca1910221f434587710ed22c841208773194262640028ddd1957016467d4c9593a639746fc8e1f1643220443e868b31bd274e72e89d31bf239744ea8cb913a632ac6c88c9523ba275432080051c2600c4590959b196a366a64ac66d0eea1904002815713821aacaa78de131561994710884723fe10bc70c49d3997232ac33689d50eea190400297ab192a27044df91dd22fe38441e18ca113a635f46c58b21277635b465f8d7093a70f0c8ee89d50c820014bd589d3261a378c6f88b212776365c6de8cbf844a34024e9c9d523ba0f0c00289d30c8237c465f8cc3848212a21e1d7ab283e0f0a65fce371b722c8403a931f1b4d274e8ee87bb13a532564ea8641000a1aac41f97930772275400288810b9617142df81570eb232fc4238e8724fe63543e58de92a9e325434e4cbf9b163a0caa787cb1be11d6641f97930eb132e6655866d13aa1dd43208003000a38a46fe8d7f1c2a32e48ee89c12a9e1aac6f2883f0f965e4c7254cb9800a5eac5908d9f044a1e9c9668e49058a4eec6e14cb588ce08940664cab8006393c653c04300de10ccc724ca1af5617142e48693269a01ec8ed82fb241647bc217856a992b360c21793d4964b000c7274af3a3fe5b8a388d2ed2392610a30bd3bb1b8a0b1470e43c3afaa5d3a175c64527764d7c8ee86171ee100de036809480072c94440887d192a000c34087690f1e3842001ce3d006e11c4bd58af3000638f401b846f1c09000e71e803708de11c400186a90fee369495784ad1b6d00de64a83c3006e380c43e82eb04ba1db2175c4ad1b6900de1e180030d520f7400297ab0e22351422980432ed60f0c3888c95006e5eac43e91bd20aa12b41758d928e230f0c00186a914021dec73d40378786325401b888106a60d3443e87690eda1a3413443c3992a000c35497ab19420f0cac687f71b4612b46c98037af563dfc6ee80372f5606ec3888d788787328464a803700061aa4440887d0f4a329c73a84ad19564abc6cb81bb1ada0f0c6cd4cabaf5636bc6c981bb197e35ba650c773000632843d28e7505d721f44408c95194e38f4256929923ba27041754ca784b61a343b842eb9c4e38f43228671000a36ec1e182ea9943000c35487f71c2132562558e80956b01a415d4a01910221ec50049d788e23662404cb151b351fde440887b0cc2089c39d471180d241021e1c04313ad0f0693a917f0762054c98286151012203c45b8cc30dee32a201bce3d00061aa41d880052f56220443f887b10fa055c01b803b0782192c1e1865b164a11bc6488ca7156e2ad465483c50c7a254c33586b90d021a0c35a8ca519461ddc3798e7f0fee22da1e1c037021216fc2e483c30cca14d21e1c3c10c9600dc01d80030d520ec400297ab110221fc43d887d02ae0f0c3888e5308de329c55b8ab519520f1465186f30c7a254c3bb866b22fe39bc45b928d0d1237ac739880726091c461e183c100061aa4bd58b2508de1dec65143c387821bc401b803b00060014bd587731cea0f0c82a87a48787192c33886af138247746d68b211b410f060018e5d006e0424ba780370212000c35480052f5616fc2e485350cca0f0438883c3192a32442cd8ca4992b5eac00287110786130c5128c990b323252512c59b0b2e32d2388c58d0b1632442618c9487870014bd5887d07861c445128c930b2e130c6554a2590fa1ff464e8597098632e2388cca90ffa327a1e1c665110221ec1e1873b044e382c43e93531c050f0e43e8e6d26a6455a1e0c88110f619c497487730e6639ea01bc0030d520014bd585bf10fa17246e3941f0a5a2c941e0803708e2324455b8ca90786166c2c6859712a647746528c9f194245fc4e087fd144a336c3888671099e267a66dc88110fe21ec0ab865b0c7a1a0c35a873322ad28960028d5319b61c4643e8e7331ae20dc3888dea87832c94bd58dc7283e17242df852d00061aa40028a2519c2352c23783c123ba270473a8d538ce21dec9634d4baf56) (q (ReplayFast.packedGroup 6 0x1b64a4d927c88874274c52402d86c61c0c2e9888c801314bca508530800b49b4001c009005a385c00297ab0006334c33385bf0b921e9a220c81f0acd0f0629e8dd4805b0f04bd5800319a600b4163941f1b821104bd58003087e0272220c1331af50f060028e6a805b5eac00180051c4e199c58a85bf0b9214c2002d7ab0006334c1a383513162002472e8003005a22041db887f0cce4a3474080031f2200b43488e87000a5eac0018cd3058e0144ab3843b242e119c1e0905b041a1d647428e7b0c86270a1e0c0031f2200b434380092f56416c320942b1ca500b600497ab0006416c01686172f56000c66982c7088219041e0843b0d425eac0018cd3058e185c2208641078237d422086412f56000c21d800503762f3a1e0d7ab000656440048f910cd6334c154800510f621f472c8de7127e187472a8e5b0c861ea422184291082360471f81bb0f9e0f044f24441800611049f8893e8c830024a088e528c2f000c7c886831cea5eac00186172b223e44344868f0c8237d47408153000610ec90b97ab19a60b1c7c8866b20b60834002869d000610ecbd5800510f6326c0dd86a1813a364234ec4671c9e3a1473d83b10c861b7c34f89cd139e22dc4e087bd273d19060048e5c8c2f000c00497ab20b600b6a158dfe8013000cbd58009005a110c04e455787ca159a016c7f70012000c33397ab0b7e172404f85568013002400197ab0c2e00b432098e10d425644736464180065eac320402daf56000c30b8009005a190672395911bf900b63fb84bf000600b449f84290c8100b60ab80030cce62ac6ee80031f225eac669880902ae199cc5586970d3a1aa43fb82c70c2e002425f866b000a0164016808f11a627148234809af56000c00493648fef37e400480032f56564470e46178012000cbd58e112b22361c70e800900065eac30c9591097e24fc7c8905b00a2505c3208e790882165c2cd8e6d095639dc34686891bda185c8ab81bb108228942678cba8f4f0b1c2ab46a980125eac0758e052b1a3662016c0030cce5eac01686a92b1a371458a8e1c8d53000c33397ab005620248e3400980123644bd5800320b61bc41a983470d5208ec2e2834d156a5a4a355c44501391aa600184bf001224fc35484431b210aee2b4883680131bc425f80031f225eac669866720b60edc44085cb0b8a0d342df887d06a2055c03e80090d560aec49f86190c3a0a1435a84570c8262ac93f8309244e366c23980eb17622e4c5da8ce917390aee25f80031f220aecc70868b0f3d0aee0018f9105765eac001807d097e3e44669800508ae1e7c346869d179d1aae004807d0de212fc0018f910d561fdc35082bb08ae1e9a15dc68105751fde00480030c821aac7c88e1b31c21a041e146ab80121bc425f85c50b7e1e9c30986aa8f4f000c33397ab0b9616fc2e49217127e12946fc87a7162a4d82355c77b0d2e002403e84bf00065eac669866702ae115cc5586ab0c321a7465984d116b11aae00180090de25eac82d8353068e08ec354ce270c83000c33380512f5616fc2e4957c8aaf2c542984009897e000c7c897ab001211042ab868d0c821aa430c861d0fee1aac5958e748fef1dec73a46ab994611cc6d546a98c82000c7c885570d1a002422097ab19a61aa4355877b0d3a32cc26886ab0ef6000c7c897ab19a6002422085570d1a1a743208b588d57000c00484411c051aa62cb80088d3b01f41a9834d313637e2320c0090b2e000c00484410de212fcbd5905b0c2e18643d2461786a60d1c11d82850299155e001800908520f0e74084ab1c9d002603e86f1097e000c7c897ab19a6199c00283530b960d1c1a6835102ae485c49f98b30a420b5400498e10d4262ac345879f0ef6626c64b40098006172c37884bf242e62cc49f80091b7e04b46e44009800612fc49f8008857737f42558e068013050c6fe84ad1b61000e592800900f61a4cc70800300fa274c25f91ff23de163422c4009857637ec4e98009000a000c59298e10576380c3bd98dd23ba2704aa78ddc85772c94c7082bb1ce90bae12e92528577002400189d3097e1aa400297ab110221f43bd86410576378c33981bb00b2553c65589bf048245fc9b982eb08e6367482a92af0c4236cc98687711c690bae16e8b2531c2000c03e89d3097e1aa400297ab10fa324465484590ae651b434e8e39194a203c2ca8c9e85770014001800913a61decc6e91dd1382553c6fa4009964a63841dc800313a612fc35480052f56220443f815705760f0c7198e6d006211c46d28049001239dc345863d0cca39e41758ded0376016470292af044a36dc0c080e9011e23448ee861685d70f0c59280091cee5eac03d92011c0900261e18e33164a6384736800313a612fc00297ab02ae1cfc3bc866d0d5637b4c5586651cf2376473082eb00121e7c64b858d26cd0bae1e18e3313a62c94c708e6d0ef219b400181570d5637b4c5586651cf23764730807b2f564d3434993eb057611c46d28049000a08940c091ef055215642ab915727be210416282ea8d570f0c4e982bb1c6611c46d28b2531c239b40018031097e1aa400281bb251636dc9578e0487870aec4e984bf0d525eacac687f713ae274c25f86a907850aee4e984bf0d520aec71983c38fee37ea15dcb2531c2274c25f86a913aa000c018807d164a63844e984bf0576) (ReplayFast.packedGroup 6 0x31c2534daf850257826c1cb0514025ccc31a862f0ed6360c010801301920534100838f10fa18d43138025002618e41b38277047608d41aa87331b5e519c8ca81869b7f588c1d5460d8c1a35b26ded4c50c0936e60018236832f346c94281969b6f441c88d83fd226936d6a8f951c9b670fdc55a8abf957e3ac2582cb051b07360cb994b0593d213dc5824db180060d4c1a38277046d2c164f48a8d0c5e189c1dc83b72e66369c5828451089e1b540f58a3f21cd36be1b483aa9b5b133c9204cb584ee32d26d3c617072235b42e798292c0e17e49259515004a006c6a888bf0fea0524069873f152a2a1453584cf0bc615e408e8da58bfe5d9c4d24da386ba539a6cfc35d24c535f61b28d7c939f0eec1db84bf093e273a6cec617147f133c51f4d9987720edc6cc952107fa366e2058ef29b330ee41db90f9164a445a6cbc36f301d3656ada952a95f30dbc8ef4add8986180a568c3912a29185e5158af91b2a60a42fc862f0c4e0ee4012801b00260edc010924b2b8650c407181af09324c3c6a88d9706ce5d4c56e8b1b0c2e11545598ad101b23e326cbc0210036038c3138013030a598c317801b035e294480a878d1d3136562fc8af90c4e006c0099829050a492c0c292010f1e02541d48ec714a12be62fd8af9050e05326c9c0bb2e952be6c1486270036004c0108af906ce0d940c48d931b2a038c6cc96071b2d36663679431257a12626cbcb050bf6364c92f859e9b2b0c643b1819f2351364e57c83650026189c1b38189068a0e143178d93064a1b3464795110ec6051c1374d93803618bc456876323f62be41b2862706ce004c0c483a50036004c0f781ed1b131b3c04b4af9b0265d4cbec88ad0ec60c7c6c4801b0042038c57c4d8d8ba6174458548ad870a492c45685f52eb1362e06c97f495f3189c31c87f3076e2be4a1884992eb2156c2994d898bbe35b26c1c5dd1ad936062ee85349aff13445154d7d86420eaa6b9c01307760edc01080c71ae3177425049d78986275a651c313194535be2e88a7c9adb21f4ba64d578f3213e26a9c36f0e4e224a6a5c6cb2add35261d48eb89a8b1314a644d178e4e577257cc0250026045256bc37715ad2bc61898f7c85ab0d9416a4add804a006c17e932c95b31784bb24ad786b25ad256ac5df0a5d2b4e88384771eb50b5614d831305a926ee53e8aa30c6a189c00983b70042033c39d8a5929a21c2c50891131eca25fc238860492bb0d74b3c430785360c4c1bf830692b3130c4d747d3a4a25722327c37d2939095e12b919a875b0ddc83142578fa62b741db8e3d0006376c01e864f0772393c1a3887d06a218bc012801b0c720eb415482d315a60fdc2c690351066254c4ac895d1d0e49d44f582570f5226ec0b587cf1baa201409582f9089a37d40db8d9095a729dc1dc8e4f076e38f400d801307fa4e0c99d8e74875b0eb456a858d1a8a2b4a56ac87d15b22b5c3178639106656bc56a43ad8006376c0a883b71c7a193c1dc8e4f10fa18d431783ad004a006c31c8e2715e20fdc2c690351066254c90a8e8722fe49d433d87a9137626246ea812b05f20b746fa8067033a09043a887711d012bc643d8d4515f61f1457c4add876e38f432780031bb60ee4727887d0036004c1de883f0a6a166c2c78d171a8a40d457f8af115a647744e08e273102218c56e8e75063a4b0c0de809b1b2135161dc8e4f076e006c00980972705345e41f80031bb60d1c1a882a905a6218c191935b1cea36440de8a0a9a030eec1de8e850b9933ee3c880d0947f134451f4ce189ba180a66dc117025a052406980ee99af48f42fe4b1181b23caa4f4cb0513d22c4265dd18f065d2c465888cbb1622176c46f4cbf8bb6327e2f8861296232c4464f85f126d9327e43e8c9e966309dc8e74b11952a2c6c58886350c5e1da45548a2b09a64912588c6350c5e1da43138b110e6613ac57a8aff0e923a0464f4b11993e18d43178769162213ac57a93db15fd2c4631a862f0ed22a549ed8b3116221c0473d4cbb90f6327a582cb1b14ed2b2665d8b050e162b2265dc7010e062b1265cd0ab2046083c79f4cb587024a02659c5db0bde184a650c20f19652c6e58d8ca0996711dc5624cabaf5e2842654d8850812107c20a90fc994f17d42e64ca587f6101c77b4ca386ca5d4a42bc03d10ad32861db83b90559291e2098f00945f28fc5238703145d327e1dd83bd17393256366827d0f3924fe2ec9534845324fc1dc83bb077a08a450086090c1a0fe472785cc845308a449f83b91cd60fec727422987720eec1db83bd04522e76307860b0b9924fe1dc83b7127e12fc11483b70c12183471e919a96570ffc7864b25882e345a58dc3f715692c261b3828130252ad600d8013012d28e613c93d0944b0d946a4477d93ba1df2500c6110c12183472e919a93d30ee400d8013076e13c4228844f0d9e02524aac7bb12a9277e2d68602927f277c307893e93bf0edc88349d789a228e24eac5e50c01274e2c285791635270e2c289c2939f130c2678b049387130c58449558de24d5249fc3b71c7a182c8cd48d189da592a404c03f2cc11fde344878b26251a7620e864500620f144aa869c8f4f112c3cc86da8eb319bc2098645108a3cca179c2f3271d1aa637186e704dd1a86310862b0e6d1a7602b80e9083a023a320c1cd262d187632386ae8c2f))) (q (ReplayFast.packedGroup 6 0x2a3430b9663013212fc55485e714b22a8c2e98603134e45ac06794d10de2266453e4a2d86264fd24ebcab3161628b24e7c8631635270e1438325299523462e998b8915b48840db81bd211907760a58a8d0ba6026425f83bb076e598c6b78aa3152a2a6c92091d106d216144d586f11b7a2774a478a510e921d345548a5f03ba217613d97d88c972adc81046358d9621b22a9c3692fbd095e4a8857728f9033e8b580cf1545077630688ac819f22341b18a58813335cc0a58a8d10ba372c42e83b90036004c1db80cf04ae44648828553013207722a9c3b7019e095c88283b92232192c42e860d0c5e18e42a981eb064a0c6478488ad106a0ffc57f958522ad154e067825721c5077678483ff03b9095e31a862700261cec12b88d1135a062212bc14b0c6a189c39b873b0c96270c366885d14ee2c6c12b802500260eec0f5831f0b3e04542ef85532fdd234631a86270e6e18bc39d83690c96562c4e197d910ba006c46891fb156a07b24e1c85d0c9618d4313958b0e7629dc58d83690c5e1b6443197048c97217431a86270036004c4e187370c960a1c04c8d9914ed270e067885d07720edc88c910522660ff40eecae91586004c01080cb1eb228d2067c85d0c1a1bc4067879b15e2270a067c6f10c1a033c3d0885d0c5e189c56486d70da60da46e240cf8de221743178627139e1b5c0ee80cf2091273e42e862f0c4e0a1c36c98550026189c14381852092006c42e8099139e2aaa4e1cac315d21c1457a40cf80260edc0109137019e2b4c5628f5a90bb18d431389c30e6e2174b0189d6945f0e048ea49d78c6a189c39b8ac9226d270e1dc801b00260edc4eb89c308a5275e42e863513ae562c85d49d790ba18341dc801b00421e8413f80e3223644e42588f949387270c32549cf84fe48b478681b72101270e143809484bf097c17948d184fe183431a86270f425c2c1b4873a90bb052c4eb8a8c8c9718343d1425782962a3431a862710f6095c58d864b10ba234439d89cf145e2af44e18e60957b052c546864b11a23282517c63510f6189c39d8ca11ca9273e31a887b0c4e1cec6e58ac315f62ba43858e5491a3192c593485d8b7e21ec31a86270e6a54d44e7464b90f6192c31a86270e6a16fc6e0814b09ee192e00d80211b06038c12b8b1b14ee1834325825710f618d431388d10e76001a40dc37d0eae0364ba2464b9b0616fc43d86350c4e192c39a8e7b1b822b22325c64b04ae17140a58a8d07720ef43cc86cb028615a44e98e008c9712fc12b8b1b10f621f45618afb15fe192c3cc8e108c97052c54685e711aa2bd212bc5c50b7e18bc55e8d830c96111c6e6885d04ad192e6d08abd10f618d431383b9076e192c39a84ed156a2afc53b464b945e368455e85bf07720eec1db84a71c0a36cc23383b71bf60ee47018dfd0c96000c306801b0ce2375c703803d0eea4f9c0da81bd103635e2517cda11b06034c55e84bf0ae616fc43d814b151a0ee41dd83b7145e373c6e884a71c8e38cc73680b307fa36e26e8c6350c4e1e5c39a4dcf957a36842df887b0c6a189c27687351b8128be6c18abd1b42034c25f85730b7e21ec0a58a8d07760edc37884a70166373c2769529145d373e55a83bb076e36842df86f1094e02cc6c18abd01a612fc2b9814b151a0ee455f8db9aa5228d26d0cd83003600846d08db9157a3684306863510f6189c39d8d830f3a37361a385c5069a21f40a5862f0c4e0ee422387990756218c2cf86d92fb2050cc454db984fe038a6d0c63510f6189c39d8ac91cf5360ec6d8dbb0c1a12c47404b27876e16fc5934abd8b7e0edc1dd8abd1b053676461888c9b0718341dc887b02962a3431a86270e7632847238e7709563952650c0130042032c00183b713ae41247158ca11b412b161078ac4939f18d443d86270e7616fc4e78ac91ca934061a98db894e3100c20e8ef0937762d4824422984522a3212bc2571a0118364dd8a8d14e2176430684ef127e1ca41db8b2787762af6b3184a0956f41740dc909695572adc55e870b155529c65388a2b098e29f2538c9bb151a28044f449bb8e7e2c9c6ce8dcd1ade625c4dd8a7093cf034cbfa49bb9b0637344dd860d04fe42ea4e1c57313ce270a6e6cb2713ad372ec4784dd09c62ba26e4c2871b8b0c94b824d9d8c1a185c5544b2ba20e2cac88d4af1956a3662542c36515e126ee3068617155226ec54d873f164e12fc6b7923f0bce180c4d29169113e268c3fa837b07720ef45358a850bee04a42b84d8d8bce227a4ddc60d0f1226ecb58860d097e2c9c30b873f1b1a625c55449bb9b3a26ec2b98aa3164e3634306878d097e185c39f8aa90bce48fc3018331134a269c8b4916b113e222c3fa983893772c9c6ce860d0f22185c39f89ba9b870dec91f49bb9b1a12fc5548a71137648fc1b3837b19b229aa6cec60d1b2b1e24b584d838c1a185c31a862f0ee135fe0b08f309adb17ec2794b0b87720edc5854b278c1a3654593860d0c2e2aa42f38d7f0e7e0eec1db8aa30ba648fc3018331134e45ac44686f12ec12c9e30683b9076e1e342768a2b14ee2ad4585c089160b3bec5858f028c1b183454697331b3a360cb998b050ae618345468d6d0bba35b42ef89ba8c1b5ccc3068b0496170ff478c4acd8bca17fa564cac9164e2b343828b0a93330eec1db89989b83004c1dd83b70042) (q (ReplayFast.packedGroup 6 0x364204dc0f91c4e11a41f78e5d083a364403780450136079470843ef9c4e29ac73580f90006376c32383ef1b8e11b447e89c111fe274453b8e8715e63a042a184910a0636aa2a1c66f0006376c3238697110221ec29088050d5a4fcc3b98f7b1cf5140e0018ddb0c8e119c2478e7b041e1a7a24fc5231b8d11b60018ddb007221fc43d816b2aba0aa47428861256d11a65358e6b01f229dc74380031bb614842918e851b8e569c90c955c87df03e453585231cd503e65358e6b14ee3a1c7138e3d14fa2a8c6c880f9151a39d423483ef1ba911a60968dc70006376c32985251d0a40d48e495a685d7477481a40f99c2239745518d9114fa38f45358e6b14ee3a1c6b5888110e221ec43e8aab1b560bac64d8c9d093e3244236846f08d239ec11695610e761ce4ac48c7b317a19743c58e7529a237547428e8114221ea4ad3889d11de26fc07c85430a05127e72e8a7d154636445558dab05d6000c6ed8e3d0ca600f453b8e871102172c2df887b08ce127c9fe822d2b12477473a89c10cde4f9cad387732f3e3a12175caa31b2229f40018ddb1c7a194c01e8a771d0e389c0e681e71bea39d433e8aad08ce1a749f38dbb0ef20bac7404aad94ee3a1c71381cd1bea19f40f38e7514fa38f45358e6b110221ec556846f1cf608b4ab0873b317a19746ea880527252ab60018ddb0ca600f443d91d31a8e4f9c10687730e061ce473d4aab9cba38f42e585bf016603ac23884a1173d2a8e5518e2694fb38f47138a7d1cea105c554cd9115474c047084a7d9c7a29ac7358e2714fa36442088a9b9cba2a369f88e1094fb1a145358e6b1c4e16fc2e4806f03d64d6c970853494d729dc74385c5069a0d442e4857314d638f453e8dd50ad614fc8d98df506220b8468c8413082a39d48c88d9094fb29ac53b8e8714fa4ffc73a4a7d8006376c71e866f108a104c9339427138129ae53b8a7d0d261a1473a8a6b151a107c6c88a95808a49c2546ca7714fa1a4c3428a9514d73a1c73a88451bea15cc2e2834d06a217246ea856b062214fc1708d23025e29ac4324a7d8ae629dc74380031bb617142e48a7d1cea191c546956b137e45fc54d8dd50ad64b948d98df4953729dc53e8a8d152b2a546c880031bb63a1c73a86472ad6270447e802f02d60aa409995751b8d2a5603c9358951b29dc7438a7d1cea211433785731c4e17142e4841f0832364472e806f272a559416d83f31d0239ec6dd856b27e647f44df8df522fe091402f819894fb220443f86592526482a53bc68f14ee4e6c6c84a77a6c6375471398d5026239aa535c52b1b8d299643f887d2e41297e0098159110221fc20383fb1cea38f434386590c7929660018ddb0802101c1fd8e5d1cea38f4a0395651b5605a473d4a518d1221fc43e91b9107a14e41f1840703a239d2515c62110651e567138013036a000c6ed888110fe16fc2e48e11013a36440de81b71cea37d499a81590d0e1e546dd863d25be196451593f10a5928ae71e8e7b0b9616fc72e849f01d210442378b9e940313441cf49e98a0a162c296493f802608ec11b80a5240d0eee1c29794876f1b6c34181630dad08a681b90488043004c9e2961c8037006c0108f5708de3d3a010c47308ee440200dd12f1eba11c4885401380362a344f48a011456006c5468229097e004c1dd83b70042134c2638a7d23ce24fc0638729152908a653b801b045128fe2fb953c945b134430249d389ce6282313c5d31b3d006e2fd801b029918362f888aa819f1dd4acb4099871622c2012c5850e92451a00dca2b0c1a006c2fc924a80372aa400d8099019e0094ada8a9b0c4e09dc52840cf819e2a54067814b151a183427b9246925f0df4a42462782962a3427398b7155218e452f401b819e189c00d8a9502962a342f280cf147e2aa4920923d125d18be39896128c4f183406843b986fe28b200dc01b0c1a1fd4b0f83b8877b0c4c91243b982962a3401284e7248226948b48a5f155207762f394b4804b033c54a401b8fea20fc067809902962a34306838104ee120410086172c3e28fc00d809904021834240827707020d9c0a58a8d2f320774012887b06a9006e069814b151a02641b3862f0c4e0ee400d8013077a256c0a38143145a15c40c389d3046a02cca9449d789ce18e61be8ba2804b00940098639054e467cadc87312539273e7c7984f2199185e1c082772385033e04c8367019e372404c8367050a5c1400d8013012a18bc04c8367019e0a1466c8a5123f6052c54686170c4e0c840c3973b0036004c04a8ac1155e2ab4c408ab914b2275c4e78ab294b316546a54a5181320d9c66c860d0c5e0e0410097e12ccd033e0a58a8d0c2e0264306801b0026033c52c8a9b03ba28ac55485850bce18044d289a722d245aca3a8a5f2f32025455180990c1a5e644a88a5114ca021c1898d7b231d29660a598b7151928d62f38ce0894f335ca2d41dd953662dc554858522c629aa067cd970133052c5468099097e033c1b481dd0c2e48e46b78a2b14b22aa453e85e70176129c54d858522c6180c53589ab11d21c245288999850e5f62253d855019d077606784a730aa0772253c60d094e034455444a782962a3404c8a95019e598c1dd83b709ee178425386f12f6d033e04c84bf02962a340678aa314b22a5401688d51422179c4bf8aa92482369c54d40cf8296) (ReplayFast.packedGroup 6 0x2f4458421f843e08c41aa4a51898a281250bc8950b7222bc8d6869e845708ac1b482908fab0dbc3ea87df23be1c6c1e040bd8d12477c37180bc903b2074ae849d180ea483a4e2c6e30d160f024b3d16712b925962f793a2920f20e476588328027004ca5148ff80265912477c0132ce9234e009962a9177004cb92489d80265e2244bc013306921c6009983690c3004cb0e482180265f1a406c0132cfd201600996728ff7004c7b947cb80264eba3cac0132d8d1c3e00996188d63004cae3469f80264c9a34ec0132ae119de00995b28c8f004ca5f463d802657ca30fc0132b89187600988208c2b004caa045bf802654c22b7c0132a7d150e00995528a07004ca9744a98026495a24fc0130add11b6009929688d3004c94643ef802649621e1c013112d02f600980bc8783004c31e40278026009a10cc3b104310c3e36986d90f3207b217dd20b0c561192175d21300164fb215dc06f274107160e2926c8337174c2f390630c020cc4c3a41998ba6179c6ce4163808e4aea07ec5c510fa1724c6882ba81f3220443d86550e65026e035933c80e3000c6ee8dd7036e35e2030c70f19bd016e3ca805b1cea026c7278e270b8a1724030807110b2218c0b185671cd60bac20483fb1b2238f40f58045061d01c6030805b1cea026c7278e270b8a21f42e4807101fa03e473584090802364472e81eb27924c8436d8cc1311a13bc2b3857b1ac503e607c805b1cea389c04d8e4f00c203f432c85c510fa17249e08e87033237542b88545196103f671e83f907f639745468e6a80e3018402d8e750136393c71385c50b9201c43418a6501fa0bf42b480f905f501c6030805b1cea026c7278e270b8a172403885670ae203e40cd8199a70236442028a9a80e33a1c038806100b639d404d8e4f1c4e06646ea82eb1cd60f040f58d91270604b424f43c19c4e026c727805b1cea01840388e8703320bac735834d06a232bc3ff8c8906221a1c17dd48d03350bae6ea8e87069a0d442048a5f1b2237d418881eb05c232220ccc07100c2016c73a809b1c9e389c91b8df501f232bc3ff9305121223f40cc8e6b081229646c8419980c2016c73a809b1c9e389c0cc819ba5ae4e0a0ccc0031bb614842918e852aba371a07ec87f10fa1a0c41940718136393c1ef806180b639d404d8e4f1c4e21f4038853902c601846fa81d531ae3274ad78c9880c3389c02d8e7500c203f20b1c85910c63a1c29d8e6a81fb004c02d8e7501fa3a0434080710a72026c72780031bb6220443f887d1562327431e863f0cb238f41758909260a0b74407883d1d0d03f602d8e75013621f439f80f9193a38441e187491cba1e6464b40f980b639d40308e2680e3016c73a809b1c9e389c03880f91d0219dc07e89671222058c6fa8067033238440f3887d0eae32720b1c5c50b9248dc2b8856910b61f2a07ec61507c637d403292371ba903e6009807100b639d404d8e4f1c4e000c6ed888110fe17142e4868100c22ac496f863d1d0a18fc32c8e3d26de371c17589610c2a37d491b8ba90ae2058c3e5407180b639d47138c9300c3079c708405b8136393c1d88e270006376c0a885c510fa1724323805b1cd6101c0cd8e8100c23a1c2b3853b108a353c6a680f919260c743a4874f101a3462030ce270006376c03081b9037a37d44af8d9080c3066c740809b1c9e016c73584071c4e21f403087cb1bea576c3108071106e0b7417e83c1253d01c604d8e4f03363a0402d8e6b080e000c6ed8e110ce2389c2e285c90a7215a430a88bb07de00bc6c84061880e19c40018ddb0c8e20fc42a86b11d0a27044df88fd24ea557403084b11b8e37546dd80fd05fa01c4483812b1bea14e44af95731b21066e04d8e4f00b639ac20386711c4e000c6ed887f0b8a21f42e4819b1bea1a342348a1705f6257c42a883d1b223a1429c81bd2ae64bbc4e544698026220404d8e4f00b639ac0cd8df50d1a056420386970b8a172474385670a7621146a6972510c9066e20380031bb6191c0dc806703363a1cab592ef2605066e03380031bb606e420386710c8e1a24aed883f1a36066c4df82dd24ea294202dc05b1546364202dce2700b6216c3e58df501f2026c72786710006376c017840b2bb618843448e81095639741f793e92ae50fbe0018ddb110221ec4b0896511fa27144db861d041a1dcc3ba87351cf5016e07c809b1c9e389c2e285c91d0e2a8c6c8840b00b637542b88545137a324c2348df480b7026c7278aa31b22102c0018ddb005e3a1c07c86710c8e1a5c1d8815110f621f41f78df500b64b0c30e88050a061dcc16e846d260a4a7c73d890912221ff43fc88fd0c3e356437c89b680b7102c02d80031bb600bc33889bf138a45fc93a88d3095255cc047853901b240ac6dd45038136393c20580031bb600bc338864710fa140c2df88030a8655cc93b92728b7f4a7c3fe8d1e8a87083434b8805107e102c0018ddb005e19c432383b102a221ec40187fb2ae625844b288fd136a27140b586f90c3a0aa473d877323ed140e43d887d1ab21ffc68e446d8006376c440887b2f3e0834290899b1c790fbe0018ddb0c8e026c7278e2710fa0be41f78469839a38421f7c40b0ce23274643880f0ffe4bc4ab940f99c4e000c6ed81bd1551026e3ca8e2714d639ac07c809b1cea1a1496e8523291a37546e381eb025a)))) (q (q (ReplayFast.packedGroup 6 0x2cb62e98a00961b2a7c5968393161a05342ce84f1175317cc9b64b0d961a289c1c98159002200640ab8a73012e02240a68c7b064648845264b2d953e2c34008801910c61b2c3668a73012e29340468a27072605342f995cf14f2136477087991e192c360088019161a1b2c3668a73012e2934591c08d1ddd2c361c9814d002200645d48095012e2c3452d97fd050629540fd8a270b3a21bc3dd85f3258a573c53c4b1d86ba46844454b17a3b26302583c58522c52c062bf880310952bb67899007025a3f32160c2c1144d2b2e1c4815902ba04a4abc4ac78bc25f9a520c5ef0b16184a4dec24520c122862f388a48583290422180cb064631ec0a642ab90b650c2065ca41055635cc06582c1152e18c431d8d83106a299c1608d8322ee2a92065cd7302ba055c065836d0fde0b62377c84b29320e72065ca9f152e0aac0658a66858713bc3d240cb91420d74b3c894911ea251c8b583730196110c0ac80110032055c00f814d018e2954a688a791582025c53981f1011261b434b8b231d89032e221814d0ae635cc008815d02ae007c2eb80cb05b214cc298917106da170456382c3018e1bbc1e598691e8a2c1c2bf8b008ddf18c43148159002200640ab809707b607c4ae786d28197175c2b986310c520564008801902ae032c04b81f10da61bbc2f785050a5e573c1ed46ef8dde15fc54b46ef962e161c57642c3965a15fc58e40cb9ae61fbc52082c30f76175c2b988a10556110c008801f1af62b1c4de85c10b9246b41b895cd128e45ac3778c9701951bbe5608d830dde534c54f49bd8556008c5208d73003204ac318863b10720fdc3f782c3036a110c0ac801102ae007c29797a12aaa032cc348d8319721bbc05d8f391e5a26f47a34ac7959615fc5634d8390fa0e448d64d7b8bae18c40ac815b0c7605740ab85ef0a0a54ecaaa89650ad220d40a292a29ae70aac5208443065135be3fa884885570aac4504d6b8f8a433a450c44314d90aae52088a11576290418a88a114aa0e744a38e0f02ae40a47068011004604547de8aa514c2296c1bb82ab30592aee00c801f28620bf4b4648a194820c541c4815902b60574a21826b01a6050c39f83110fea22843b1839d129623a40088023022a2a4455d968091430e744a2916911420ddc5524acd89a22b32450c8a11549359e2f6978e9ac7174c1ce894d12fe2802648d15d29812c8e1708d4e948332446b198612ffa004400c80971ad61b3c2258a411ace2c8a6b5d8612ffa0564008801902ae025c22684450872423c848902120ba4254329867f00ce15fc97d90349acf134c8494d63b0c2004400c935c9ab3156c2cf4d4f873252644264d4d86c634fa221c3830885126e288849a9a9713b4b1644439c22056c0ae844306d20d526a3c43f089214ca221c44314a934de45287770c05110e2218d371e92055c10790289a6f004400f80c68887110c5134d23953e1f1454b4ab1881e4f9a221d1ad0c6e18c431480110032432c39a98691a461e4c24784ed2416025c0ac815703e240542218ab09a47432c008801f018e348c1d28f3d30c205640ab8a4d137603ac7694d23874a348c00880190129348e31b86290e6a004400c8d892ff9347e0ad815d06ce0d5268ec73106de622268dc38306d246b266fc3252d51328631b8631115e32844554cb1953e1c0c52a4c7b829631ea648c159002200640ab96e92ff931ee5308cdf192200440118a6d196204545688aa50bae5db43dd85930bde2a7c1bb850506b218c400c8a6707320a544a3916b2da216842ea8c7b14f25e849054d198c620064278920a9a2f203c8c24cdf9922337c54f4ce1812e07c266fca611502175c2cc8a6d144e0d842f981590022056c00c815d02ae184c66f8aa506ee17acc619881128a299c8b48389114622943fa873f062256841848143012a293413980872e76460c9104cdfac0e50c453387f506e6359a658c15902ba0e240948823062132be18e86d110d532861c7876a993b175c2cc8612992316646484c9b94aa02ec53c4c918046004408a8c90992f13ac3094c91992e176c31480110fc214c464885330b820f6c64cc4f10c25325e2ed85f30c265ac43f0848f0a65324e008801f018e56d4bd44c918c6e18a445396b106de1cda644c5db2b9e13bc39294b0990f389c8d64c7b8ace15a43fa811725492ea60ac81571d8e07cc5264ba582ba055c3f482d2974709e468b41978ce6065a586c27d0d9e5ff2572c089305d1bbe5808b0715ca574c58645bd8e2616f445885b90b86477c1a286ee8b7b0d041a591df0b7a1bba5cfc70f246529ae4158a6a96db1314a434b278d0a4daa58dc4c9099e2e92585c0bb17e92bfe69b8b6716d61c045b64afb8ba631c257acfed1f7e04b4773469d84de1a741344af395865de2578d34d0c2d2ba607995270c052b4e6528ef095930f044e28681089d2b16137979710192b0e00a800b01912b062eb83cb23ce165c2e3852e957f17a426684bb87be12ea55ec4e30c092ae627e8534956f549c0794ab58af21802559c0bd115d2abe28681210ad52ab6415882507812aaeb8b800f24e12aa61ae94ac8f630d543d88894954717c445f4a9b8a8a108a546c5312aea14b253ed66b01e929de215886a94d717d44554a658bb617bc30996b10fc245c44f4948b009e566252fc36d112929662f885db115e) (q (ReplayFast.packedGroup 6 0x203600888608f9700444104795802220323a0c0110f951c3e00887948d630044387469f80221ac2323c0110d3d18f600886468c3f004431e461d8022187a30ac0110c3916fe00886148adf00442df4543802215ba281c0110a8512a60088502893f004425444438022127a1f7c01113910f0e00883ee878300441e143a780220f02013c011004d0b060319306803f0144650401988ba2982008c3a70022110c00f81b50031056e860853b2159055e09781331d5d007e00f83a7149a0b041b38e110e820e84b82401f829a0e9c0ab815b149a0b0400f836f046a3474bd44db38bde47ba221c3a702b6055c9a584429b5740746d59089036e3c526d5c1bd03723b326d3c703099e174c8b74da1aa3a36d489a84171e19367e8379031036e3bba6ced0f120de06e48184d998baa2aa26a8ce93041e3c7a456c8ad2442407c0dd90589933179c6c84a6d9aa212621d3c3a700230534008801f8296007c5364c878bae32621d3c3a907460e9c6434d9189ce23526c4c36b1d95360e47a8d7b92920e72513c5050b1615aa008c011144d35de1c688009aeb14142c792eb31a615a26b9d34d3151358e2f088989abb1e8c37187a49a9f1ff4a49857f1ab923be0bc88ee9a97038406f8027113a6082693c6cd04fa348e0fa804303dd347e15094f4974701ec5d14d1b80f64e5268cc6671629342631083da9a03177c3f096b10e3e1c4c44a886506861acc94d83c09993063cbe24cb18a0a5532652c279235527e62e987c513f2254264cc5971931123624684830a221732650c2c727c5326e007800b0255324e1b1961a99230d64bf54c899b065d0263ec5dd1a95087e001821e838b000c0e24c7b80760f225d2c40919492c962078b2485ff0d2417f41cb8006072a5d1c00325ed29062eb8a40961b010498749658b162592557c5f7155d2b9e1b39736877b0dfc1de49e98bae27a2567c0470e791e9e0f487a695971784c624abb8cae34223fdc34b0ff52ace1a38d0082b30564c554aa58e3a583a54fc433272d1ac6aef86b085df0e1c1774a978d22349a548c3492cbd18f61c3863c8ca7194ca094a898692624a540c35918f929ce32a982694cf000cb984a618bd25a623cac3170f29296e1be91748447000c11142bf80060afa52ac2872fbd16be1b785ae8ff70d4c3fd4a238bea2ab445749ef8bea27561b4838513032acc925494f870a5452497c3750b42169425c892713020cd44a7480190f6578a3e1d851247d1eae1c783548e83347c22142b3852a0aca326c36f174518ee2f3892e8033056400c8157267e5cea31bc4d12e5118a61e596388023004431b814c86e3176c30942ad86b232420aec2c90651032e3fe8f668023052c5368c9302ba51fc0088f4d1936176c39284ef1912128c290889080230044308815d0c7651fc065837104fa176c4d6839306522aec1c98a410c9900462f98011003218ec649815d28fe032c9c5837104fa0e744a291e10bb618a464486131a3213c43cb879107b6477c96582ad154a2b9ca0d8ace86e329340ac80110032055c1b8906f206206dc04a8eee86e318ec1c9815b10f60cbc1b8832c81970564008801902ae032c52680952e750dc61b6960082bb324c1b8815d0e820d5c1b7839b128a252c8b489dd1002525c54847418726360c3e1415d872618ec43d815b02ba1d041aa8389135a0ca23a0c5f3072618ec1b7836d0f561d021b8c5f319260e4c31d887b06e20ddc8d6836f06da0e744a589dd0e8220043d5c329065e032c65080d105fa1eaa400c1571e9a40c452a820f1522582c55247c394da1d06548984b154919365368a97154a574c540463b919e31ea31bc87b1a3518c64659158884713c43d24323825233f2166c5ed297500d611e87970469008e0448422803f2a7c1ae8323152e007c552837700465ad45404023803e2a941bb89d5153e0d742c58399128a45a401181292d7633f2011c323003e2a9454f8a9706ba0ddc1cc894522d24d3c533401f806a2a045658a6706e6360c4ea85f110fa2a7c1918a9706ba18dc3188019003e162c2eb85050b9a11940a78a91004629cc90585870d46159c3fa8d4e8047004401183cb2f42633c1668114829f17c4ae740358a7227542f883230c6218ec1c8803514f222bc41c8a5b0032007c5138abb01c65c7a01ac035072221f454f835d0c6218a431d815d1522053c47f8cb1072e252c4ee960b144d053e1918a611a462a5c2bf969b0ddd00d61c88323152e15fc43e89d5153e0d74511814f06720cdc1ba8a5b144e29e4548839d128e2524495916b118a00d45308d23056260ac37782b31112213c01c864d0ff2200437986a5307900d62698323152e2a7c1ce894b13ba251c8b5891706ba288c3188629029e18ec0ae82a911fe295465889ef11121e143c097a5291e00d43de87c30d321d04aaf816a94f317c4a8849d5953e0c8c54b8a890ba62754540989f3181275654f8323152e2a242c28cc9154a27545658a6693ab2a7c1918a97151216142e9895d129a25fc4ea4323953e289c1918d6315110c8e54f8b0d06462a4431b862918f62e941b58735196243ca191ca2715220d741c986310c52004400c839d128e25348b5897f29ce29e45968a8918f60c8c5268095010e35cc36b84eb09a63c326b9c011003202540ac815d02ae4054148828f2dde36146ba81b91aed) (ReplayFast.packedGroup 6 0x17e44c04a3794f62a8491c9855152636b454c4a3382ee2a2a3b1c7632f3128c643a83b507663dda4c8c7f52ebd250e4a1833b1c2526361da83b11319263e13b8a84928721d41da83b1076617ac3fe898e82ef052c0bb8a6e91f31fd467e455188c20e9a23cc1f3075207c2239d40f0da505de0bb8ba914e905de2a885870be6154441f8177128611cc47c858b08f21a8c5184479928628f459484791625250e26584cd147923e60bb894311f228f24a1c1770aa220fc3518a3288e7264454941778be605dc4a18a3b08e6573c51b447382ee2ea453d808909de11ca51dc5d7097e184a4a1c943099a28a24a1c58b0c2215445d483b1128628ec70b8a491ba6446a4a1c58b0be615440bb8a431606385c4a14a438b1618442f98ba90762290c288911b24f60fb4907868b0d0a01d43cd8149069a1222521c3af220d28ce1d783b1227e447c98c910c9463184451848f981122ea447c4a278bde289a518c3af0762446c883931922692646265864a9287250c1c88b0e8aa315442cc8a9888f317a41c884788aa315442f981772b9e29ea4b7ca650fc22a3247cc3af076238aa239c3af076211ca2a8ca93175223e45198a430996192c524881d146217cc1da83b107660e4456888b1285e28ec39f87f50bd2047425989910aa123e654984d311f238642f98ba912de2bdc5708b2f0712250c92f8b1892df17cc5d4896f07222b4440e8adf12862b6a4b7c5f317522bf4571838912862c7c2c98cb091f3386454c8ba914ea134c47c8a8312d32b4455348f9811215f408e8e1d027623e44b749438bd211e2325c5ed07620ecc6fc4479876a0ec41d9857d1c3a25a48f0898b096a5bac2a444739e0a44549de910082ef11e40bb8a9285d70fb4907862100160f6a0bbc94305d611cc5209431105603443ad8825074e0e442f8951124be27c443e84671752175c28285cd2486003400e80af2eba05dc29783ef22e105de2eb878d0f22119c5d48115267251940bb864b149d295e1ed89e892870bac2f884731752175c309943101a251ec3c88a8314ea0ec42be90a685d70bac553447d8bae184c2e087e12d626324a24853085d70bac2eb847311bd0bae1bb82eb175212fc710947f08fa20fc5148a5714ea38a41ad894288fb0ddc1d78a291532295cb5880bb0de25734a67847c9c573c4c88693bd223d363e1d783b11c9a363c71d42eb8bae11cc5d483b507620ecc1758aa1145221cc2ea8e2b14ea2a9c2be80890bda2a0c282954d14d2257458e89450f7616dc2968e4d1b1f4ef46c74e2b975229d4714c587153137d634782da85d738845148aa10be6175c50982ea928729d426c8e1d12860e62175c47308ce2ea41d783b1221a447c309921705d64ef48ff88ad149e295c14181f088e711cc6fa8aa688e7175c71085f110fa119c5d483af076203446e9875b21fe1844288911b0b9a1194054800d1eaa499423991249ba74b4ca18498d9ba62632710c479152538761d783b1011210826fac5990b162a6470e8a8288f32ea41d784790bb629d45148e21011237d455385af14ae1c1405d92b29beb0ddc6fa4e25873a59dc82f4df587620ecc26285ed1bea525a23ccaa117520ebc1d987010baa0d74a738a0f12e611e4710c4d714e9250e4a1894c9c3f0e3c52c4e0186ba13147004e1d8afe385a700c74d14092ea65d484f1152638045144e0b8fea386a700cba909d6380470c8e0b14f62a9c2ed8ba909d60ebc1d885af14ae033405d8f55084e3d4270dc11d1501382e5d484eb14f63804550835d0baa382a70cc3771c19385e1bb8e129c2b0ccca2f4e13876a0ec42f587fd28ae524a707c29b2dc13836a4b897d1c05382e1d783b309be1c04a5494e69c13099c1884ba98b2e2ea2703c4c52e8938163dd888d0de259c2701c5ed07620ecc3a497e49c03052c5374dfd8e92134cba24dfbb15a54b26fcd7a71beb1d24a3c4df38bb2325a6f8d78b14f537be3dd978c9bdb17dca454deb86ca4a3a6f4c4b90b4a17fa6f3c21d057d37963ca81489bc713446f0c5853141338e3028ce3135537761008343054208dc6528049004d376e6ed911107fe448a6edc417081643fa6eccdcb0b4a206a123c379031a091a6ebc36714a918c63188a209ba70ecc1da88d68a8f168c2d087fd0a8d374636584ed08b11d1613a94428383174ca39945a80bb1a94043948f0f0604ec07981c30382213c42686df0e8a017432898e69b9f0dfc13d95d52a26067c1a787f52f2209aa6e6c9dd122623a435280870e12523c10781c29b970df42688dc98eae48fa6e3c729166137162e88a3493030e141b485e11301370629f853b1fd536ee77481b7205936e602697189b6b08041394d37929a25fc4a2916906ee179c2e98d3727c11df63be8a0e9b331c046cc4d4ba92e134c8db49019fd63fc429d8fee89ab1a0c26a818f0f4d210e157816a90231ea4421881082d724040b54d1d8cce076458a4d0183b641025cfc65d0dca0e9a008c0111a952b260088d00930300444c049d5802227524f7c01113dd288e0088a22955b00445cf49c58022271254bc011155929860088ac8817b004405e47d580221f5252cc01114b124fe008893e8043004401040138022004a526c0112b052726008989c91a700447a548bb8022234a44ec0111175225e008889c90e3004444b4861802221c2410c011152d))) (q (q (ReplayFast.packedGroup 6 0x12ca461c96111b60302123c2470299192614a8fe6848f091c62e433fa83625f4a3a424798c6091c19f8b432b8621f41c188c30c92317c2688277040237c46308b2d2f0a26ac18f962313ba5f045e94649ab8619245a148c3968617e443e83832c0e496c4618367040209dc58486f906aa0a9cbd8898dade22f4a461d5c30c93317c2f28d9117d510961b18da6867f091c6318b43067e230c32482770849230e64986490df209dc10083670ba60e0c6328c5f182a179c3a4915b06c234fcacb8dc3134a31443788c2722d246ac6d8831b235e030c06283550fea225c1508b1906191be613b8a768c932c5c5f5433f848e318c13f833f084b174c6328c610bce16144619163131a309a19fcb4318ca13442e985e70c06269c8b58a25070630541b0888d0de210945f5833f2d2a3142212ca2504fe0d9c6eb8cd92f9e309c003873f1b850cfe0bb85d30bce180c4d3916b144a30541b0888d0de209fc92e8c450b060224233888b0f8219243dd8a7f135223d44d5896b17d61be419f873f0ea61e744c486970d9a48542128bd318f65dc219fcbeb182a179c30189a522d2370c44f8c270fea0c6c370886717a651045b2424798c62ea419f82471b5e37c45a14df988b612e26f8c5d318c2317c58984e71bb347649204daf867e091c6d78b429ba74d540af8dcb8796167cc514daf9802318462f84e72482269c4d5916b11d227740168beb0e9a03643c191a501e61a5c5e9807d1b5b0c7c6d74247867e50c43fa824718c230544fcc58513f1091e2fc924b0e7e2d0c1c18246920f5934483424786ca21f460085e509a2036459689a5134e26ac48e91e122d623a4bfa84b918a2116c6d68beb050a1ca4ba98ca32c460c7c61381f9048e2f4a6d6c5d306c6223407986f1011231f46224d8f965a03644d2891d04951e46b5092a904860a9a19fc33f18be034439f8b431802139c2f28b2d01b236444d289ab17d6247447489dd1612092c079878303762f4a19fcb4309a230045a183832c0e27c406887910e7e17e445f87f5067d34de224975c867f21cc6138c1506f20a5406c83611a6e2f4c5848325050e2fac0fd833e9a6f021c7f380f3119224e23c8c365064235f452a87911802309ca578bd297532ea463148c38ba63184589858511852c4e5898c6099630d8469f4c9389ce317a58bcb170bce31925d4cc650ba62d0c6e58c00965f13446ec4b29850a35f258fce0511152c660d38026962f364462f4b1392a23052587c72924b92c0e043973495fb05840438af7a0522b8e8268ee095c316142e98a8295bf18f46ee4adba99a228a553c757098651da550c36f14b12a663a4978e95270ddc8af94b495171664ae74a7b84025e64a21873f01a62db2081c10314f52a0e461895085ff040c13b8cb505fe29ee03b812a94ef0c84bc24a758bbe16ba537c68910f64c4cac383032b760a6c0b64a69899e1d24c4b4a658e060d8c2679596945f0c7c5174a6386ba51748ae967894bb34dcc414a4f850a33623dcc68f0f7129262fc8a3c948702f44e28566946f17d41a088b12a8e288a519c5f50a0a177c43d889123be1fac1a08a232a8a22c2518c7e92f19285e36087a48787177c1e1889091571fa416a47b9a3de0fd403a84988b73227443386bf2d9a0e9a1a4c87b2eca56ec1b687e30b7616e438f8713142e191c1a487b911561d7c2b74a29ad62163c564871f0e26275640f8815074d26461038896931b0c4cbc2496987ae04522dec38b104e22ca1dac75b0b790ebeb0f85050bf20ed424c417782ee0ebc5454959925e2aa24a1c5f70b7e0522438c353040a080ca27481b8fc25ac48e688648567467415943b38d9621b4438925c875f0ebc2c2857915322a0c4b48a29075e15e45418585153215cc282954d14d20dec2fb85e70b0629d40bb83b309a2206c7068a5d152625644d2916923c2228c45289430fea1cfc0698567029a09fc8e596c492b30ebc2bc8a830a0a161454c858314ea15cc5968dc515421f846f8464b8e06324a2a4c75f14d512f654b85f50a0a0e442df961f02920ed667e85710b1a50b21d8c5e512b10ebe514817715160ebc2e98aa10ba229ec1da84d1076229bc91c8a93131a380a1d8ca2902ee2a2c26883af0ba62a842e88a7b076a192c3028a9313621c944659613300e298a1d7c3af076212f47268e3b1cce10a453a8a290112363a25ec17715160ed42f38a30876b2a9c1da817702990ed61da8a830bea05dc54583b1076628a42a48a932a22492c52e873f0bca134406c84bd131b25e43024549945205dc54584e70c0a26948f085490932034c4a1c3b10766179425a4549876a2a0c1d894310ab6159488f43b59466178c2a48117023a29a41c48a4314de250c55088730ba6264454c960706362a9c1da87f527ea27541b08a62876b178c1da83b12ebe26348eb833b2a092756537831b0ba618042e98873075e0ed41d883b3134a269c4d585b722d625ac44587bb13aa29d4bba8a2893ab0ebc1d8859b1c8229dc716499192862a842e985e3076a0ec43008995134a298c4c589910771250e2ef98551532250c55385f913a9250e1d889430a8e475c4d48a36948705dcb7d464b899e192a4cac5d3162e25422a4ca330bc60ec41da8549148629bcaf4899494870ec41da85e30a92475c4d48a370c0128f62ef89d4946f17442e98a369477) (ReplayFast.packedGroup 6 0x5342698c370ede004c645836d28620344344873f0f72176c2d7839d0a26252c3b289dd23ca0f0a289c14d0d1217cc06085db051a561c98990ad2136551c0b68891065e14a428b851305ba06d483390a321820fec94f476f98be30dc70f86698ede19a270fcc51018205342f8889b186e2d0c7128e1f2a0e0dbc39f839d09be252c4ee8a9117d538ae1b788a69c4b03040a685db1c4a16bc6324e25851a26ca081c10304d138762b797da9c2f0d6460a47df8fbe36be0689431102620326b7c0bb0e0a0852692c5d118a1070e04386a52ee2070c157884e8e5b1cb438d83a695270d645494c9f8bca03643a68b6c8d231a4441e4c91a37e0a9a631ccc90c8d2c4e8ec8a0095231c143c04a7fae22286a4f5c62527591356434886f09aa0eda31dc4dd0e0218ea4d9cb43019a22147a4498d8ba6180c8ec94d092833184c398c648b6b16d4a19492f8d4a213a442cc5101762faa060c0c118c51bce1b5890688471b3443340ed89d6165cb3840c1848e1bcc2ec8423018236bc5a185f3071a22141ce8945128e252c4a4916922d623a447a8c6506ee2504277898d151631846748c2701da165c62281772dd63892076c92f01a603840bb8c45079654b403e80ed01665a2c25086f1319e1eec93c492f8e7e0e340a4951b022e2f4c82f8087188a03b409a83cb016604249db4885968629e45f5839d1296277462f870309a61e0439f95088de7108c6d78e1d1685108e5a182471b5e03043798423110a26cc39f892e93c30ddcbcd492f86ba24ba4d9c38706ba5e646328bd3010e45841ce8c5f129613bc13c8fa71226470c34b9654925f359c6324885848e030437988850e7e36bc211892f06ba0e6c4a29169131b26cc63249418cd2317a442c24701821bcc6d78423125e2214277872904f21e82497c37706e63492442c24701821bcc6d7842306ba0e6c4428c5e8f9f1f3c4f58940910b25148b48669af4e3192314c87f2455108e53c82011686108c3148373184e19a413a97990e8a1cfc0698c5f18c227842698c452d3e13ac2cb81432b9519a653c839d129625244ee88c518be31844978bd309a61cfc4c6948e8c53108c53c820116860d741cd8945129625248f089dd118a19a43148d89110a16942d08c5f18c230542699189131a1cfc49784b901a61d124c6cc610402362460a87c518be587cbcc87f52fba24ba314c2012d0e0d741cd894b13ba29e462f8c6109a6263439f87830d2e1a8c62284eb0b2e18a24c6cc2704025a1c1c7887d2c3e2a948e187f52c8e062c4028c91182919a61ae8b4307362524462894b13ba108c53c820104ea19a46c48c5f18c22f4c4978c150d4a1cfc3e2898c910b0d741cd894722d62c4a334c27506ba2d0c1cd8949118a252c4ee842314f219a462f8c6117a624bc35284d3291e1cfc442898d9ade587a334c27508460d745a1839b1296277453c86690e7e24be62f8c6117a61bf626991a48cd30d741cd894b11d2251c8b58945126229e443e961f0fea317c6138bd31626134c04396ef01e6034c5484423903a108c1b98c2688470e3ca1788130be2541c406872f031e20745d48a790dfa432c21188850f96433a211cb43175252243dd842302fa05ccbae898c88471cbc11c86690922108a37ecb4304ea096c04e8bd30726021c9108eef02f60c9a379c0c11b5e2d0c12386f3071a09e41008a7918a2319426385ed06ee620c85d8945129613c48b488e9188a229490281768de736bc1ae8c5118be57aca7340c19b5e030460086fd1686034439f83752446251448e95fb17d503066d7824701821bcc60048d981125dca37ed223128a45a4a3a8c648de72d0c911894b11d217cc06c8177190e31120bbc0892db103060bb8daf048e300410680c1168503c6358943081830dd4233835d14fe317c8b080d90e9a134c9118c65125e45bc4a2894b29121bcc37e891d11d22774125824d01e603c43c181fd0112020433980c1188a23645d488b70f7a3182211c5d91752327ca18885b18be311427290e682ef091c6d784231c2d01760bb805c9c5305dcc734e2182ee5f5a37dc1770df526260bb8988936b05dc4da494182ee250245bc177116d22f60bb88bc917305dc45c442388462d0c6288c0129ee2faa70ecc5114262faa70cc203112d108e2118b431c32300462885d5244625144a3891d22d6387419f8c649c3b0e44a1880d10e7e1d7c58980d906d657c4483442398a238645a18c010baa488c554894b0de223a4b0a808701122f4c62286cd0506108a70bce171b5d38661ba8c009c2f385c5a14da781b21d346d34e1786ba385c62f8c0118a252dc6324e1781a21cfc62f984718a136be6d78c369c2709fc1b3872915ce08046f887a10f4a08dc3b081e10cb61b62587c285161d38362c38e058d462132701c65506ce2b9c10084810c2e1c5c0ea86872ca60e9c43f82f2949f0d9c5274df1944a09fc1c083670e5208046e38dd72f9a1e926e8c2852ea536be0a5824693c313944f04da78e02137c5028781066a0cc48b94ac5871a052251cc38d0e520dac10082792bbe28e4b268ab3018a1874b4b8ac4992717cc5454c7b811260c25d4c5d909d6167464f49e181121a8c4f04b19889e1a3cb1c4b178c223c4a4efc611221925f61e5859b1ba111fe38580bb141e28444b9897f13be11fa4b0c3792309236e3a9889f0cf6)) (q (ReplayFast.packedGroup 6 0x34d48fd4f3f83be3cfc11c4f5783be4a8273cc17303e13326c148367129e332410086f904ee0e0457397e119b217dc2e489d510b62bc42408cb508d233560a4876128412bc60a18cd493ab0d9c100827719b21be41c085c90bee5f840078af10286275466a8b0f10c235ce5988e79046d2bc62fb8381196a35cc0a449d582862bc42b4400f86ce080437c83810b9217dc13b894f2056050c66a8569103e599c8de95ab13aa08dc00781869ea30d9c19282812e0933262c78cc89e4f3d5c2794cc9999260a41b397051ea260a466483212066242e28286cb06ce33644a785f707064234793905d1215423600e800f0486250a6aec5050f463574345844092172acc3ce87711216188c4ea5033b0520c847a88367199233642fd908d0d7e1acc42c83670bee0e0c2859032a11b0c941908367129e41ac31686210a0a423c279908d1ead423e3d1908d8d1617dc220506b9f4e13cc394879d0ee2188c102823b046e03140c35069af9a08ea82ec71720b935763d28d5d20bb218444e88649ea360a41b38cc92e0a60a41b38cc919b2253c2fd83252dbe41743b684f709f22a94bc6903d1c3e217c7a85067a0ce431c0dc9028a0bb134466490baa0b321fc7288ab29b7736ec8355047903e063c36b5035a1e23bbc0dd906e9eff41246a1d0e1037241a2664d0351efe60a41c18285129e0d9c3b68cc90d72350c81ed78d154a22726a1c5fb1a8536e66dc82171c8940de2fd9829050a3dfc6a1c4f71a852bae7778aeb21d940d6c148281013a3dfc1c185f7050a0d9c2828cc9076e40ce67e902da7fe159a664c5052a9a17dc436886f103e332444e87e9110208144ea8243255113ee27d8060a05709dc9248468a04f2234811c36118314076039806903e93fc682082349ed318847b44af1a85a2bc27f7d3f70ad91f361a782030f993fb60a18cfc9fd72b0c99e4fe780d24e127dfc37d0f853e9e3d18d5d0ee132461b38fa688d30e041b38481196a32448df91bd250e11a2648c38104025de4240801719213e9e100827715ce5f8411a8f8d16293e46ba1933e9f1b08ec33082349eff0ea4c1447b78c5239422e4c5c90f6e0d52285c50b0f6e3df6b5083a693ab275461c96a09ef70a0cc014f77883e104c7794f7389b618e27b8c44f008a115a7acc5f52a213d5e3948aa50f3a1acc1d34f5586d6465a7a8c3e50d293d3eadf8b489e9716ecafc4f3186d605bc14183152d7e5ce47984f458e022d1a741ce831ac9396e2618e5a9e7f00fc9504f33840a5b0a798c36b2bfd3cb608897a09c2f1fc470b4f2b8a0a159c03c92ea853f1a3c1b588351e8218cc14f82d90a661dc40bc93ed084e1e8c113879a9e4f0f942204ee9a2c62f2a765cc7903ba302225ac5e508ba130c25a4b89899e2e2275cc5050b1e5532758c4c9167d3a1e0628d649d0b163c67e8e1f8b1e207c70f4e8387ae03142514e2f905e38ba73fc65b0da535de1008d769cfb42ec7c780e91dc139e6024929c9acb359406180269cef133c2618bae9ceb561c989820504751eae43e82010f5539ce412887d1ce60a9cb508a969ce718843128623054e49a2717ce730ad9242e73a8e2f121539d63168633121539ceb0f942d093139c6374892c9cdf561c4584e6582de0a0c8b24e639efe394a72fc3910e2e1c8c5114e5b8b0a2ec254cc3591531383e18b8e0e9cb316ec9ee4e578e7e527272ac34f2bdd394e14d83109ca31cbc38e83a69acb35940134e4f8b1e37b2726c20104ea08d2725d63321753926b5285689c8f2adc30240618eda018489c4e4580065c72721c4490876014a400c46d1001366ea908b251b3643e2720d11f08663c4a71fc12d1e1938f635c86c5074d38ee19490ec9bcb0e346f24e39a1da3fcc0988eee9c6f142c2b54e358c0a549c07a4e3184b214da717c2a72d41376e17d85cc960b376c5824e2d890a086c74c4e2592fe28b270fc505113a275470bc3d516e9359623693a69a8713448734cd58ae233542b54aaf825a3f22286c50d0bee2abc2b88cd58b2a32fe8ff942d2385329600e850d289d322e3938ca498f701bc81e4c37965e33ca53fcb2f19a90b8e0c682e28777527ca7d83ba946b174c2f2874d0bfa4b548d249b3a8b61ffca3448d988da0d523b7cb49166e2ccc59d8b4d0ffe516c0c68a7e8e4b030439297f100251c9646c8b43018256d4009836910f626cc39282771a4a31846328c5f18a21dbc51a8585231e5f644d589a9182a2f4c48988f5118a070a392cb43136623643924a7585ee47e24d9ca750181236606098550025214e3fa86e08edf317c273876e8e4b31846328c5f1802077427387248edf31846138c6528b61c9691e92408cd30bcc314861d04d516be1d0831f2849145e0968fc2817b18743d040138182053400980bd0bb613bc2f9861328fe1c944488c871686148425198ad267a236462240bd829a17cc05e8013186e2d0c060947f019a16bc64388850a2e350c2668f5a8a2f221428b45af96860304a3f85db09e219a42d78c508cd303041b691df0f2e26ca2d7c8851c2e319462283772d4e31ea28bcc4509b23d6a05ecb4301820534009947f110a0334060814d28fe176ca1880d10ebe1d6c6b280bd197e0db428b83c30eb61c7c3c586b106523cf228bd4310e82214c38f8faa8027317c61b80130cd1144e27583cb0b2e1142009cb430182) (ReplayFast.packedGroup 6 0x392253fca7f29d631fc2c28d2894ff48c4138887d105711844f645178a2e3fca3edc3830bee05241d481271aca0314b344771b0520a1426885fb09f2142e1d490e684671ca46854221806a60a41b3828107064234b9f8221046603fc23cc1152f450a8e4d2823da2d246ba119c5f70292049c6b297b32fda031404983531c5a27b2110d82906ce0a04bec8035199217dc1c183ab2e7e0884119872915661e743d086c30d6e07842859199047108cec1485fb006a0d9cb9f8383211a17dc27c84d10466050c07f811500b63f2480189ed08c6009c0348e3e846700d4c1482810bf613e41c1908d0bee05240938d65018a23ba110c3672e7e0e0c84685f705025f64039876d0aaa608c39482a715665fb4b5083550ee2080c34585bf2a7901ce1408367070642342fb97d9115e209441589f1187239cc72896a12fda45bcbae86c302e611e201ac2330442050c74c982906ce40dc1c183ab047a33248b38035270e1f6c1198221305240dc664823d1d32050c8b38035150a53acb788d1e806b0d9c1c183ab2ac60a8c84680ff253a00d43ce9719254100d639194911dd200d41a7846d00e60c42151c7a30f4262fc32a86b51dd20a8c31e423384423a64c148367206e0e0c1d5823d046607ac0ef87a31ada01a4049908d253a11b401a4233b0520d9cb9f822102863a641c1908d01fe0454c1483672e7e40dc11e94eb199208cc3678f7b0f4655a437884bf30ce34d42c28c770bce30dc53f860306c2565269ac58d15d908ce2fd915c84433a64c148367206e0e0c1d585f7047a53ac66492490292049c1109563035608cc99f9041013a1f6c477844b20ce347ec338c7f0b0a34d2119d829206e332411e85fb1cfa08cc27947db90f6354cab4970f0fb60ae435a88fe84670d9ca75838307564924ab185f70292049c0d5972b1bce5cec63f85850b1a4302110d829070617dc0a4812724923a641b39037047a5cfc8b386cf1ef61e8c11084330892024c7088d1e84431b3c1c185f7029249241b3972b0466088423c85c923d206cc2c68566a2cf17ec81b915d89a213cc85d4f7d8b0a31da6facded1bea3fb2774c82910623df274cd0370bf613dc73ac4d1217534d67748bdc847b3324c148367047a03fc69a8e99253a3cfc73a868104ca5fe273ad829199208f407f8d351d323cfc3b6836702864a742fb915d150a39d43c4823b254208140c386210ee139d63b68fa70d1239d28aed82906ce332411e8e9901fe4a740a18d351e7e1db42fb82430aaa39d43c4823b08da01d4a9e50698bca521a73ac76d1cea3e9a79fc3830bee0d9c92f88af104a20ac6a095630c7a1d6c950817b22dd3a6611e98291a6a4e1c1c185f701fe090c1b385fb050a1db427b84d104e2497c45786e32d4239cc1d48143253a395457a4d35b05208f41c180ff04860d9c14083ab253a34d403481df08da08d269ac23d01fe60a4140929d06ce0e0c0a183ab0bee090c6648d352862608ca3396a10ee239d6345953c9a6b0d9c14097d90d12155473a88251efe1d6c511c6c3074d0a8e151831082fb3e3411c817d22b908f611e982906ce34d4988868114462a1492f97d90ee208148344a239a6a1a04988823d199260a41b385fb1d321e345118771040a08dc11d8f3f2f720e0c6dfcab306ce36fa79fd82906ce08dc0f18e7c94470d9c1c297530eb6288c36196d306553a6655983670eda35043b5838522ce08141d596231d3134d6924823d199260a469a8d411e7e15548b9809d153e41948bb8789089208e4999856ca2ef0d9cb82809d074217dc0a4930f008a16342275173999234d411e98291a8245cc8bac7891cf945cec1483830bee0524093908d199234d42fd823d06ce5c141958f3f1a822acc3d2962309e60814236877102f21a2c11c804b0b1a115279fd829199208f469a8d4106ce17ec2fa83852ea622bc3af875b14460cac412863d0f4a59242794d4186ce1db443e8385075609c419582051a8134d611e982906ce5c1469a91671e7e1e24371872322de608cc1483672e0a3cfc1c1908d28ce23bc1108e1106a945be1c28a229a6b60a42fd83672e7e08f4b828e991efe608c1b385f7070642340a49467024e34d4001817111b13dfe1c2875b1efe288a74cc3670eda13dc2fa8385115e3a646768e72953f2a7c3458fa6a2cf0d9c3b68385075609c40ef90428aab46e43448554a2cb41840dc90b0a0870814b444f7f93e239e27abc03f1ead392e1bf862895bf48ecc3648ef9c963e3a11ecadf30520a141408cc906ce17ec3b684f709a221f42fa838524be22bc1dd82710fee188c374904325520a041b3814906aa0ea4093855b0aca08f411293a91efe115cc2f9130847b02c4477823c95bf60a4142834b040a09c63b6958704e1069e0d38adf06a9357e2c28d5e9ae709dc10083671ae5068665a81a11ac92b7e15181a915bd457e0d38cb49efb0bc47be4ca790fa329a46ec8dd0ad92b562828ad49d37195474d515d869e041c2365119a68a410416b4cc18bea5b3a63fccc1165e31fa871c0ad20a542ae92496e512854276a7c8bdaa11f1814a9380ee8047160c0114f819f0207d282ec505211e417404b5033a066301a847c045008214ba82ec06b00de522a819cc0912a22fda815c829074d347e2fb812108da4aa42e485668247048c68f4e7f83ea39fc0f64d3583e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc845d3908d150a17ec40f82270bee16040a48127044205f425f8b910e523a0a110c28506ce0e0c1d583210bee492c72f877104425b4c27987a482fb2e9c30289a911ea052408b817d04863efc5d08b7d0ffe2dca0becbab30fa2d7a030d829004a0a141b38383075617dc282908d088216340308129249215ac6f680ff105220c477483e7022a29fc94e863d02f90186c148441004a0a142c6890b006a17dc2c0836707060eacbf8850507760cac0a480610d9e08cc6dc8b4d0486111425f8e5b1cae1e8a222c5e70c061f0c4d3916b0889110601a98290b020094bf885fb08822e9c3a5925f169a179c30089a5134e45a48b5947508891d2e01a85fb305200942208ba70b020a141b3838307565fc41958061169a179c1218601293a269c8b5875708891106142836707060eac2fb8505129e163c192844120d61d2c42c8f2a8883163c282862d0c421acc2208d5d0d163c9a3a5d06b241621642b344fbb0f62ec2222cb7d16fe53e45b843bba11a050c07f8ddc87471a142b3424386f61d2a0d6c383165101ceb83911880c30a142fa924b0ee21c8c0b982390d86207c92f83672ea63dfc7ab823300e50096121802527d600d4c148367074606b492f80610b1a0eec0a1972d19f90eee012924903590be69f5937b05f215b2030c5fb0db6027403041ad806a60a412193eb0bf65b7cb1b83bb035a16343438061963613e4030843da2363c34205913487474fac2c796df26923364411831b00ee5fda113d4ef19a900962fd8243006a60a41b384fb044e0094ada84f71cee0e8c70889ad087a4924ab1443da70e03fc44789ba87470e141d14025844e60a41b3970509f600d4113824330520e841d1876d1c2235b42c6843d270e273c5bd8b7d004a2e0221ec58d0a0a38fcbd0978d0592507c81788ac874717d492f8d41116109c68b29048844f17ec01a98290752089cada8e12844f60a41d483a309f6090c13882270b1a1b6c04e9034844f13ecc1483a304e200d41d48243044e02749c38e490a0a36743d384450872439c73b97a116ea2c3446e4227848660a421e822684e300d41218b59169e2d6c6648b5d099e1d342c2887d0bea22c46de82710e021ba45aa4e499a02010c00a89428d730ea487644fb89f660a44a7876d006a35b435c903d1c7f17ec716c4f71cee42ea27dc035048660a44a7876d07520e8c2fd858f044e027435c903d1c25089e01a82431c2260a41b385fb1b3e40d4113865b09f65e8c709c4f71cee439a27dc5fb163613e436b868509f5384666495b51c212d564f68b549c232d645a78b5516be17447b94cd5a49258d485546b987ca1ae424a4cc996b22d3c5af986b099e18e23a5c37d16e5193e3a5864e848760a41b382812fb2335407f82430706207c0a18f511bba16346644ddd9bda33f403a98d111b330e446c4d6d8bf62c6c9374cd5b05235b43b6828106ce3324bec80350bee0e0c0a485050b1a33546dcd1e930dd35b640f836705025f642fa8385115e22c48468e7299ab273c59b4cc9806a17ecc148b1b09f20a0485d481f85020d9cb9e4495903e1a5217bd2172bae08da01ad829199200d417b849519aa347c6b2c7291b62371c061838104ee08041b38a3901c20d546ee95629a1712043b0838104ee08041b38d0b249218f41958db12c453356c148035092a0bdc5738381040233241b385f719aa050c6b9872322ce342c31e861d07ca185cb2b953c9a1718a4b26832a99ab0e042408cd51969125617b9829006a2b9c1c08277040233241b395a91a16371cbd982330342416470987950bee121c24a96f49a1760a41b3803515ce0c7c13b97d904020e042e482f72b5233242fb8d0b01be050c65bcd730e2e18f4232887f06aa173463f8e59196e15c2685c36715ce09dc2408cb503a6071c8ba970285ef60a466480351d32342c68f836704ee2b9c69a82f705e6359430b42f3840206a482c82f29acb0d9c1008d351c96497c13b8a852b6a46f43f9978c85ef17ecc148cc9006a3a646858d1f1a6a050c2fb8ae7070209dc1008367197e13e4268953d1cba0bda69ac1432b6a2b9c1c0827704020d9c1958dbf14ce1c7439782352b3a34a697f87949a3f2b9c1c08481196a1a34a1097689a173a64c14803515ce09dc1008cc906ce1b74bec97b3063e06841b382010702172413b85f702861e54bbe84430ae215ac65bc58d197d110e22186171e525d520d0c31f06ce09dc10097b30dba0e042408cb503421a340e3977d20860e9a3edc2012e861f6a63fc31f04ee08041b387b5187233b47268f8d038e110c30b47db84023e447f847718eb645ba285c68906ce558c2aa817b104a1d6c1d342258bba0f54297422186ce17dc1c1924902924234ab181271aca0314b124035844200d4c148225270e02741c185f70a150896112982906ce0e0c01a82210fb642343b880ff0e522acc1d585f70a0a27b473a8c378bba120c24382391942502429a47dbb0520d9c1128383075600d4846877101fe1f6c53fd78d2f460b2408a47db8bf613e473a47718bee0524b9581271d0d089611287713052088401a85f707064e1c285c149161a5e8a21ed25f077640d465b8d9e844f40d46dc8d9e844b1dc4c148285044200d466485f7070642343ed84d10a160ea40a18a7f044a4facb96858d0ad9089681a8d9f245e10f42238227044a) (q (ReplayFast.packedGroup 6 0x316c925925f0e7e5d6c612489b976628f45da48298b0a315a2fad829006a11fc5a085f7001e179406c84d11402269c4d5916b11d22fa4c5c8ae902ee316c6218c570f8a01f4043924b0ee2497c4f886c118262f44143831f03e911fe01a8b2f16810d461be8757293900d626188290ba260a401a847f0bea0d4405d83bb19e21c1444d8cf3129e5edc67b489ba482269c4b89532877717441dd43518bea11fc007882930522dfc1a8894f113517d623f800f17bd11fe01a8829305211fc55885f5129e2c3456ec94f1523003c5fa45f5b05220a401a8ab115ba53dc23f800f0e7203342fa858518e917d605d94f70c0a54a44d580d313ba31e463885f5070a12649248a910e0a590c1228f3a95bb003c39c8bf315ba2c2e2c28bf095bb18144d389ab15ba27745f88bef0e025c8ca478be7178a0c7c2c690e8956311fc558894f16992ac62ad8b4b11375344508897f24822d222adc00f166911fe00785d10bce18e430189a722d611fc5f794f718e111fe5de94d116d500d600788290ba260a42ad80351616253c44d8cf7156211fc6624b0b9052003c2ad803517be28fc2c2969519e528fe30289a722d65344604403596fe00d45b0489b9052003c2ad889b06a2003c5ef969518110d461a88b7e8ab72c2c414855b3052253c51f800f17ea2c36a7b8c78961720a42ad9829129e2cbc51fc00f147e2f0c01a8b6e95e32fcc56ed16b17e253e45f047ed8ba203f65f880fd17c51f0e4d78b4a8ab760a42fb855b0f861fb456e80d90b0a2d223f6d13119f643023e1c55b001e03343e187ed0bca155406c89a52ede2d323e1c605134a47843e180d3028612d41ee8dec8f87003c30289a522d251d44498b111699156e2fb9829070615cc30289a523c22bc492588af0e7e156c24c80d30f852bc62b9800f0c0a26ac47489a522d251d45a68d9317e92b763f685e50aaa492c4d2873f15b91fb63f68f7c95bb47843e14ab199ee53446624aa799622fda53fc5171ddd26f685a89bd1f151bb6376846494cb1fc4089979c94c3174481949d58752367a35ac6b50f4520a6261882891bb3e9c34687a29053003c41498290ba203344ea85e70c06269c4b88a3f11ba5a74a994a3f8ba2090a4eac89313773d24485c3a91e99237659b80bb17bd224e5858b4c90c303342e885fb0eda13dc89c8f5b10c2179c301888f0e923012430cc0b10c22d32447d76f134921863a680bb19a11bb6376835490af30143ab8c72905360a42fa8a3c8047138c01147ed86fa2a9a2aac5d115b91436031855480cb019428642f985f25b7a3e1c4c320d11dbe82386da8e97134458d4745825238ba392c4d11ced0b2e1658e448e230dac72a470b8bca299236ec37f1bd512a61bd84a88d3f0dbc645467f91060302334c00f0e49193621693bc8b9301a499f45bf84021d122d6c2772f0915c63228ab08ad71b8c53045558cfa38a2286c67f279d142e559962289f709f434f44a9823a345a253c4130e2111a60078b6688830ed41b68441095216ec449871f0ade2a5cb3e444586ba3162221c585293911061b684a911290d465b08b7706a22e021ddc98d29a21c2c2d6944c86a3179c4c642f38b0a264a152cc052f4e302a0d0c1a118810a7e1b687ed1125090e1be8dc88343308461e817d8b0a03f62f384a6806b17944c6402583de4cac0fa400fb052009413b836707020eac10080352b6a003c92f97d919b22a1417986291a3e185c0a185f71aca46f42828ee901f9003e01a95b5305200941c0827704020d9c0078dc70e5203140618db11b7e08dc2fb85bf128637940be827706ce0e041d589d510b61432007c0353052009400781a1103e34d468f41a1b052009413b836707020eac01a800f065606840a186dd04025ecc2e495b50bee1e54bbe844301fb1fcc2b8978d197d00d6c14802504ee0d9c1c083ab0402090c01a8a4f2fb218a468581291ae61c8c31e86691dd206a41a88310806b0094121982904ee0d9c1c083ab04020a7c01a95df103e59342218d0b0c3a050c30b934d147d00d6c148025006a09dc1b383810756090c7ac829f01fa050c19595a9040217242fb80df196d03f61958481196a1cfc0e3864d01f90a7e012824330520d9c1c08201144a172414f838104ee17dc57888611ae50a7e012982906ce5f8413b838104025c54bbc4243b05200942fd8277006a38b2119c27706ce0e041d588af18fe1eaa007c27706ce0e041d58201129e0c84bf085c908d20e0413b85f7001e216c57841a78402069a110c7ff167505f628285f70f2a0d5415288c128e258ba07ed863169a03f46e18b3a81fb396c26184fa80c316349754025b0520094142836707060eac0308a85064242340be858d044208cc0a180ff1fda37b453f80fd053e0f9c2369338846717dcc1483830292045c030881f004a0a141b383ab06422a1401a817d0ede08862fb924b1cbe59243b8417db0520e0c8468025050a018454285fb06ce0eac19080350bee16045d3817d0442016c119872909e62e4485d423381fe0d9c1428a8502860eac190881f0a0a36fc23680752a7a15543d084f3186e27b2110c17d01fe00d4c148025050a0d9c1c183ab00c20c8440f908d150a0aa42fb8505041a21f492588af1cbe1dc479f850b07aa119c4f68c371d62412442b910682fb00d4c148025050a0d9c1c183ab00c2) (ReplayFast.packedGroup 6 0x23d41b3838305361f9cb5086150e66147c08b8125023e08ec14088ab021204dc0438bc713ae2f5a11dcab32c021f34b12846c837f179c2e881bf154e30120dfc31b0bce15e42fe89ab11d2269c8b589a522d20d9c1c1837d13ae42844528c192046409c3fa888b0de21eec0df8bd711820a0411d8c490166022407a48c18b3632ba0dfc5fd135223d44d58913010e5dc457482af048a06fa31dc5e70af217442fe89a9118a23d44d589dd122623a44d3916b134a45a446089d71f3a18ec6b448c186ce40cc6028c072e7e01745e3463b8c763e7463745418bce15044c7889b968e2d2c6588b388a8317445a38639166d11fe26197f10966179c2bc85d10bfa26948b49461050a0d9c1c180350bf6150423f8b3b185e22146168dd717961f6c0438f0d304a3c4a442c2012926268c198873f033209bc3788d7288ff179c2bc85d10bfa26948b49461050a221423f8dd717f22f2c1be8087114a5be41228e4688ff26948b494610ba211fc6164885a8c22cea2a0c3670a82080472588850e4618f430e81a90c2d2216100828506ce36c46b982ef2e09150652785e7096615e42e885fd134e45ac4d29169050a0d9c2a08a85133240cc7ce8bd9010e430485d91eb1dc10c2e3dd94b3281a0424bb88bc6847708ec11c834f040605c444b830a8a832cdc7ce8b48896700d42fd8b4309ba19a406688851eb613dc5a18dc5135623a406084b330aa20dc4a08f6689672d0c26e80c106d2266407a808717a50cee43a845d0e9246bca4b84b30a820cec46b48298f762c023f6d46128ea2fe22facc2f131a2f8a2add6b10aab2b2438f87130c2911fe8b18bf91f3a309a234d7bf04e50ec60438e46806b00d4c14417d9182045207ed16b005900d62aa894f01fa316c2aa803502fa03f42ad87250bce11a423f8603134a45a40078be91b2231641d88ceb184911a623488d530aa2eca2adc17d01fa31522aac03501fa05f42aa8c55001e17ec4f7855b09ce13dc8ad89ab17d2315c6e68bd104f642ea2adc5f71052226a2aac03502fa03f42aa8c5509ce179c0078c5717d249044d289ab22d23734a2d8bd10ab630922aac0fd1681090e8ec802c82fb05f407e84d1168106860b08af682fb05f401a80fd1eb2316c13f8ab1001e2ddc2f38603134e45ac5f48c251b861cfc0d0985518b1068655885fb06c6223437881a082fb00d47ac817d01fa316a0bec2430bce00d413f80fd30ce1554542817c8aab15544d3916b18ae17d462c417d98ae05f461245558c0618142e98d5e8777177caa88a32876349240949857063638c20d0c79d16e21e8207ec0fd0762068439243b181fa00d4a8b800f076217ec07e85f7029a28f406685fb09ee1ce42aa83bb0b0a18144d3916b29a214dc5a54555873e2cd21ddc5e5131a31d21d8c0fd03433d6401a40fd81fa1794c4f855481fb068439283b1034217ec1dd80fd029a00d4c2a80bb001e03343f68c770b0a338c5ee827b1e911fb605d85d11b8a26944d389ab22d225c447495d90fda1c14a9947ed8bce31bc5eb817d0ab630aa07ec3bb076206842fd814d30aa003c5fa800f006a17446e289a5135626a48b488e91226277447a88c517de179c1208bf11616017407e8bc50ab704a45c843bb876206842ad8b3d006a61542e88b4d0bce180c4d289ab22d227745a3870516921fb4a47812917222cca1d8c1a1001e1ce406683bb076214de05d8b0d1ec90ec600781a107760ec45f2800f006a2b7429b8bf31b8a26948b485e7001e2d546758bee8a6f37144d291690bce17dc094831b172235d429b43bb966a28a42f3889307762f0a514c98d16950ec60d085fb001e03341d88a29152302ec7c24a29969a2d242f385850f850ec600780cd0bf61ce459a84f7073f44dc7ad92110e022fca0d0c4c3073e28a41cf83b10ba2090c0d047ed969205f459d439f801e03341d885d1006a2dac13f87ed1522269c1cf4a91a2d653445a580bb1e911fb601a87ed1522289413f800f0ba217ec2f38603134e45ac5f18bf317c2370c1b0873f111a1bc45d0c7a1000e2dc636584f28fdb003c2f285d10fda263463a8c2f02fa31e23f6cbf516161fb21d8c3b10bf60534121c87b0bee177c12194f10e2632921d8c5fb029a00d413f8b7724920384094800f16e231dc2c283b096e317442f38603134a269c4d5916916e223a44c68b4b2bb22f6c5c8c3191b9d2dde18d8cd906865b825b8c27f001e2cd4578836505360c4caea8bc516be5aca5b5cc3f1882179c4c68be496cf0e1c9474b5fa68a4d025accb3b01762f8a35ac7610d69069e00181a696ab30ac6a68be2884b1d342124b1b89b62c6c48d94d684930de40c68248969f5bd40134b1b8ba225fc4b694dc962306f4b7c43b198f20ec45fa489f8bce335c44f4b0d8e0a51aa121c36910f617dc1c18505135a177c8ef88950b9a1c4c23280ad015e4924a124035806a090c5ff447fb0aa619a121c47f305200d412189ef8b9e619c4f78c5a956328a4c334a0189ce32ac01645f5a9f2304a121d829006a17d450085f70e4a090c2f28603134a247444d80d91562316c62a874d24be4b041bc8c24956317dc0078ccd147a333a500c0350bea003c4148be92ec63152414c4690e162eba2fac035305211fc2fa894f18b517d6c14803508fe17d441485f7001e179430089a5123a226c06c8be903f6))) (q (ReplayFast.packedGroup 6 0x80413b85ad0df25a1cb7782bf0a1608d418f84f70e4a2a241328ac31666256c13841d1806a02d42e88b430af2178c30089a9118a23d44d2893106d62cec08e973f28622ccc3fa82e9027608cc0dd832103a243c2168c5d1168615e42f186011352231447a89a512620e141b58b292b865cfca1887f516760474174813b166608ce0c681bb2eee2df210dcb3d0036086c26185e304ee0d9c05a95c30bf2226c3ef82332ac5086e01a80b500362d0c52485d10af2178c30089a5126217e459c8541161222fc59b8b3b16661fd4b6e401b816a21f42a9918f003660a20bcc16f10fa0dacb00820307160a6cb50817b02f21ac444b961f1cc6126200dc0b50aa60dac1898dd109860e2c01a801b286229bc068401b816a0dac1898dd10ba215e42f18601134e45ac14d838b10fa17e4b0396010f9a2a14140821b042e0b4c16887bb0a4a14ac00d84bf09b63d1444344db977a2efc26d8b5c8b6f302469f8c048aa702d401a8b43167a17e451e9607167215065a489951695136e4d488c51356277435291a52d6e5dda261c035168512ce0b78e4c86a3386428f433b8af21f4a13ec27514f5059618e827d033e349c00894431322377a065c749113d02d6c1480cb016904de08e95e4816b00d45a684dd016a0334449813702ca0cec1b28c650af2338c5ee97e110c10cee01a8b4d016a03340b28137112613746398c65183e2fd42f1857919620d7c3828ce318f22c6c5ee83692fc2302a0b2c13711260e0c26e8c6517ea178c2bc898d19c631e45ee836914a904de44985d1026e31cc6328c7717ea630438296b9134d04de44984dd026e0d94632857919c62f74143973c826f13746328c77183e15e44ca8ce318f22f741b48999186220dc4018f66816b2d3426e85d10cd2178c2bc85ff134a478409b80b502ca1be46398c9f181505966398c1f1962615463c40b5826e17445a686690af213742f185ff135223d41b38351016a059426140b58ba215e426e85e30bfe26a446288f51356244c4d2898b126226c463b833b183e30c414a811d10065a14174945f0a96153c085810d06720de42d880a38c3602d406a80a286a304dc2e88b4d0cd215e426e85e30bfe26a446288f506ce0d4425984c3ae7e2f72259c08718ee5dc4084813b05aa045c3dd983307710d462e886690af213742f185ff1352231447a89ab12260d9c63b833b2fd22f7219dcc730386307a09bc5d1169a19a42bc84dd0bc617fc4d488f506ce0e0c09b8a4f14aa2f740b2c087027604746184137afe217445a686690af213742f185ff135223d463b813702ca30c408e881f2bca2f720b2cb4d0cd217442bc84dd0bc617fc4d38c77026e0a148b580350bf60c4c14d816517ba3cc4a0686f10f76221c63c4165a12a5acc5439092826f31e44ca8c1e823f203ca5c40cb82ca130c25985d10bce15e430089a522d2518408f80cd070600d41a8833b16b2338c5e580cb026e09ec2a98837185a1ff47a340cb86d2295441b80cb18590cee1a880cd0bf6136c54885d10bce15e430089a523c245a419d89a689b717442f385790c0226ac47489a712e226948f0916906d221d44cc84db017657646d48f5b1ebe292c8f58e9301122f3c2238f6308ba236ca9985b709fe1bea26dc5d108fe61545f8447f86d2179c2bc8601135223143fe8d2d10950d462e885e70af218044d29169134e478426d85d10bce15e430089a522d2518459d8b3506d226645998351166e09fc5428b3929c658c21a8c5e70af218044d291691f3a08eec2a8b4882cb047c25985790bce174430089a722d6059426e8b3529a22d2a0b2c4b30ba2179c2bc8601134a45a4a3089a723c2047c066823b0bea059439c8351131a0cee19d8bee86a314dc5f941658966047c066835104fe179c2bc823b08fe336418d8343068a15045f980bb19c605945ed454184fe33641ab831b0ba217ec0cc86f109021cfc3b0875d113e1fd42dc448184fe2e8223fc27f0bce15e42e88601134a45a411d838308fe0d94189848117e631d405d8ce313462f6c39f97831721120614d94c30ba2179c30089a522d226345f887fd1346066c39f87bb29665b0408887952a6e009a23fc5e70af21744300823b134e45ac57889af0176338c60e8c75213a0c6479e43518af211fc2e8835088ff179c5ef89af181108ee3e18b34823f11fc11d84b30bce15e42e885fd134a45a4a3091e1134e047c23f854109020cec615448184ee08041b38e4b30ae120439f89a3067631ba240c4810c2e35cc0d4872c8a8312cc23f811f0bce15e42e885fd134a47848b489a70676179c2bc85fd134a45a46028f9d30aa31ba26dc33b168d047e23f811f0477136c26e8b46823f12cc2f385790ba217f44d2916928c211fc08f8541185e09dc2f385d10bfa26948b4946123c2269c1c18885185630b438086f9047515062e88137985618e45fc411f8bce12cc2bc85d10bfa26948f09169134e11fc1c180350bf6047c4c78137063606fc378823b067631c211dd16b0bce174419d9026837f263c13b820106ce0e0c6d88b311ae608dc1aa8ac319da16fc024904105fe045427b8af4826f263c13b85410bce15e42e885fd134a45a41b397d90fb604dcb788bda826f09dc2f38885183632c4637411f896611fc2a085e70af217442fe89a522d218ec08f81bf1d9631c208fc31b1352) (q (ReplayFast.packedGroup 6 0xdac25943ad8d7e0e9a105d431041620e21a8d481049105e60e589ad3052006462c8019037e05e40e585fb006a091c6129867020626a447a8365070a15e42f183ad168204dc5e88b0914aa0d445f443ad8bf600d4123801902f2072c612811d30ce040c4d488c511ea269449885790bc62d0462b813710065ddc5e882e902761a5c18f818b00fa36b40fa8be9050e0d466c88c54839705e40df8019006a072c009969b0759072e1a881bf0bf2072a1a8c01902f200d42fd8247168205341a88c5730ce040c4d488f50af2309408e95e530da2f4462183252e4d0eb66098c251c3630d21cfd54923450c5e3288842853f0ed406894310ebe209c358856f053d05e60bc81bf0bf2006401a81cb18a230d42bc821918aa274c5a04219876a0344a1886b10ebe1c7c1e141cb947a06fa0bcd82930ce06fc1c5887d003200d406085790206269c8b581cb06ca0a6cb00821918b200b45f4826502f25a8410181130fe2225c35883b884330d9462a95c313322d045ff8bd101b213441d841cb837e581c01a8019073e03020dfc01918b6072c10c81bf003200d40098579043e348468a89d31725087e2bc85e706f6203c08f85a320c506fe1d684b5043206fc43d81cb0712130c1b6829b2c020c5c10f44c38bce006461a8c551532304a25ac219037e00644d68c3518ae2b5c60943ad8432072c00c80351ab634e46928a68843308640df81cb30aa006462a8579075a160462b848189ce1ff4211c2a30c090eb600c83ad18a9087eb0987ef0dce0b4c10f917a875b040c4d2916918ae1ff48d7433ba36200b20dfd867006a00640e580c1020626c44658579037e0cec1ce8d3c86770cec52e8c34867734ec22287d2837f00d400c80c1020626948b49461184a00640e580350182316400c8103134e45ac4d291690bce31540ee802d06760c6c0df8be90e1e2ffa0dfd16b0032315401680350bf62fa45a084e717fe06fc3788c1306c2565a19dc39f06262fa42d68bfe823f518408e811e85a35bf4af242bf8b0a2a0a0e5c019006a072c1688d2530ce316c4d68c13300e620456b894d184a315c4bf95c1057e132462142d18396006401a833b18a2316c2bc810306ee0eb44d887fd101e232c62b8c253186304cb6582d086771114628833b18b509c63f482708397006401a81cb0b9e16846929867186a316c2bc836930aa26b4bf8889518ae304c5f487bb0ffa62041af8c25109626644fa89f717a245a4495816115b5072e21180190396615461a41cb8432108c00c8481186a040c4d3916b134a45a42bc838306ca0c845128b2918b631645ff8be928c24284c5c8c250fea1eec14d83b9077a219cb6081cb05a5120610c8103134e45ac4d29169084615e400c85fb186a316c62c8c1328c20d8461281991116293c18d86f10f762d045f484b50fea42846c68bff0e7e120225ac0cd10d2219c2cd86cd2882310c04e80891aa23b0a211c0190432108c4d68423186a040c4d291690af20e0c1b28c5b18ae3164a3087fd1f3a066c6128bff0f760a6c18982d505a6530cb60811108ff0b2c103802688470e7c62b8c3508fe316a1cfcc5706a331644ca8c12843300d400c8c50841703443ad95c328620e4443e87ad0f6a354c1aa820b2c520862171c3671ba10b461b687e32b760c5c14d871f0e2645e430a8422857f5ac42cd855484e30dac1c48317053652ccb6082d32d421f9c165861506a108ce44b8de48207178c55a40b58722040c24c401b86d6580200cd871305202d42fc80350036006451e80c10bc615e413895c3046509c606684dd0bf613dc39c8537073d08ce2e884dd0bfe26ac47489a523c2034439f82331b2628fa119cd8b17bd086e483816782ce082c10cd63d0931070eac3876b0d1a0ef2086c0b319b5006600c9828814704744b04019816a292400d86690af202d42fc84dd0bf60064ae184f7014622fc573885b2261028e1b380b500321eac149801b006a570c13b82012d0e090433483910386028c4839430814717442bc84dd0bc617fc4d488f5134e45ac4d2898b126226c410d845d043231d46178c1d023a04dcb42880328be0ba4086810b0a9e0ce405141c38ba219a42bc84dd0bc617fc4d488c511ea26ac48989a7131e602c10d823318ea2f6c0e18c1c846726ac4ee89a722d61c04c008c1b291e2f2210cc5e3300234fc60d8c0d066238520bcc36702f1006600d85fb046613dc334857909ba02d42fc8019117e44c442d90e680331744334857909ba178c2ff89a722d62694498801906620ccc10c8c0514c23024603870128be221c5fc87bb04c908662e886690af213742f185ff134a24c48f089a7072221f464f8d8b18de086c39f945f2c3e30ac4168827053609943f888fe82f305e41898f6a80331744334857909ba178c2ff89a9118a23d44d3916b134a47842db8c9f1b1603646388a8f18de086c39f87510eaa12d400c888d1116587c38387bb0f7a1fd410c89bf04ca30ac09b86af2eed09961b3817906264f0a119c3670ba2006c334857909ba178c2ff89a911ea26948f080b50bf200d4142924b1ba21cfc4f394310932045c17e963d193604ec06496c88037006c05a85d1006a2d0c59e85e30af218044d3916b166a53445248b4a843745ac6388c1929f231ba0e8c37905c5006e00d821b305202d41c2836b10fa00d42fd82d103a2) (ReplayFast.packedGroup 6 0xa1c36689d70126010c0128c8f0b1e074a4ebc6cd050e002c4e181f5257e012495591e9160a5cacc0e8b84936b61c40398979070633544c889b19362413404e86cb1b3926c66cf944120692666c38807312f226c40a189af06360c941d494ef2ed626624d7c0350bee61c40398979070626d452a82870d9a40741a196e1135e0ecc04b49b5aed606044c88d751b3d26c62fb987100e625e41c18149249202c419283a9261e089c4ccc1811322409443188ac816300d4c38807312f20e0c4a184630bee05240939249133229541438345016226bc99e83b38b2a0eca4d7c6cd050e270c0fa95192e9247ea4ccc5f70292049c9248073044e060404a8d9f13232d445978c8492f32e0c5978cfe924f31bc5f8842518e92496267874d1b791bae2e3897882eb0474401854a81fb2f8c5008c2a80e703f4c148175001e01cc1b29431124e1fd417186eb06260d94b9f89250cd125e62ee8dcb0a6924962c08103134a24c459d96dd16651bae07e982902ea003c0398365124e0a140bc8669001e1baa460c7f712f22b32375c5790dd51fde26880d909711bae2fd90c10b3e13b473a42d796962cd42128b4682eb05d40bc421ba86203443ad8a970e421a241b285f9072221f437582d7075505d6a1885f900e621f4068821b02ea561c37489ed02d917fe1bc8924843750c406885f900e60d941c8887d0eb6086c053c0d110fa1b7454280a719f6230210dc21b152e17fcb8286eb8bba27b428287f107aa599499c85348ca713b450b45ff86ca01cca1880d10eb6086c34485f907521fdc16bccfb05ad086e344839104350b5e43e89ed104a2a5c23185510fe25dfc063417583861bac36e407382f203442fc88bf02ea06b4ac386e90c4620641c8887d06060d3c1b2973f1afa1fdcadd94df13e20c844a78f55053a17ec123857900e61fa40af905505ae145428c886f1b760edc5a983f7023a41448868653200d0a769c3963e80e717ec12385790bc61fa40af80730166415416b85150a3236ecbb0986b097e17fc4d588e90c6d05d60bc85fb0bf222fc06883911afa1fdc190836510fa25d4ac3828b0dd61ba41aa829d0fd2057c0ba98ad257629b24bac3911afa03442fc88bf1032496c190836514aa33ecb6b8551315a40e4536492787220344a1895870d120814483492583f6179406c84d12582249c49285a512fe2b32468c5d303b921de4018b9a8bfb15dc43b44bb8aea17f219dc97f12ea37a2124c7fd185903f6c3880fc83bb134406c8ab7159903f64d680fd03ba2cbc59e41dd988203f607e833b06ca0e0c25d800f1c1e1d5ca3a8b2f143a2cd40ee8b3b124629541248b3289770cec1be80c10af21d5c597858129390cee1b283830676003c5fa8b4d18f2174c2f2976309a203646398ae914aa021c5ee433b818215e42f1832106ca0e0c5a68c790ba6040c4d289ab23c223a426880d907622f7452a8c730e9a276c25d80f31b1e2fd4627807d03160a049d240fd81fa05e419d800f11a10cee19d80c0931f1ff44078b9691a351d450c8a1f22d625fc4688605161616148be8b4891a313445a58b351d6237bc468433b86fa15e43ab9475143e25fc30284d11692160422141dd968e2d2c59a833b03b926365a38b4b005a2cd244dc4e715f6180207ec17901fa226c007872901822d342bc84d101b20ec45ee96bf0166423c03e80891b5a1b3c627489b82f231dc2c28b4d18f22fd426880d90ba62cb41b18e472a52269c04480b322d6313cbe5888c81fb31dc6398b4d18f2226c27385e3248219a44d380fd17e9226e63b8c73169a31e427392411b2226ac5fa88e91226277440f8bdd010e469435296172ca120ae2fb889b110220aa4b0c5cb13f5256e2cf90c0928302ccc0d48ff8112138c07a44bd87ae0f5425e48c18f9a50c2455cb1f17f90d2697f8111020a4d82105c3490415226e2fb87e90b1e3a142828a311c3e40b443248878b362c7a442c5d3183921de3fe906290c356d40bc4843843e34c2413cb2d18f1205e5fa946117c51fbe40b96cc8fcf2b344bc8abe8fc72cbc68947d3822e61b23e8c58315791f3641688270a0615423e1c74f0ea626d23ded02928824134a1f8761a18e339c770475583763dba3a8c4612f3d1546251922907aa154238cc72b0e311d0e1a193ca84b7096c66e472b8e563ddc261472b881a106420d8ef68e4f079c1974725a1de3bb40dd906c8e373c1cc0884071df91c66c5d8f048df7013c1ed46e78baa192a0abcfb902ae3e840988ea28883326c39e429f80160452105c29f06da0344220875f04151b5645b89e50fa11a7e94887d0877b0c4c14d98790daa596c34183bc8c7727dc42646398af6518a2fac505194d15262bf85488ba3167cb5544bb899612ea2e7c57b1c09129625184a507ae118c01345b98e321cac35845498ffa51a47ce44418a9211022dbc4c5294d0eee28283ba88bf0dbc519871b117507fe22f87430dea07fc43b45af88ba1d2470345ad86da2962298c5d70a6115be35f87230f49155639f80988aa71ac4ae845378b3a13c446f43c387860fb2177c20107020a141b3887b0e4e1a7c6a9970b1ae636fc67697ad05de16ba26ec6b11165136e14d82d88987440c89684151e0d12d61978b6706590f0e4e883c28967621c6548ad283a71aec0e98ea087871a2c8ff826c877311643428450876b)))) (q (q (ReplayFast.packedGroup 6 0x2cdc0c885f9117e20641c183212496496c43e819b16123944181834f1eaa0a740c4419b8bf606444a785f91302073a0c8c1c3037e070c0d681d3032218bc334819b181106460c88b3683a716142bc8ce4832306444d68c08835b26b40d641c382f217e42fd8981035a091c2f1857903a607dc2e98103134a26a44c588f5118a17e443e83650706301c0f981c317f107de2fc89811811070e14d82652d421fc40e18aac83e717740ba9685160213f408487bb0dd617320e9c5fb048e074c5bd8b7d16fe2d842c082433181074e2fd81cf848e15e40e741ad801e06b40e78b7b16fe1c2c5b041cf832230220d6c585180d06466028a0117bd029e0c8807330522fdc2fd8179035a0d9410585f924961d7ca188391039e091c48380a705c6207c1898c090af2174c08189a911ea2cdc5fc8167826e2f1a053c5f924961d6c0538166839f003c10d41ad8e8206b43908974832301ccc148bf7032206fa0e5c8372295064691c8c090bf648e40e582470322073c0cdc5d3020626a447a857906ca2cdc6058c07043e1ff45fc819b05360c4c18541cf8ba6040c4d488f5134e45ac2bc836507062f7c59b8c0b180e0d8cc5c821f03321eec5fc86f105360b544b0810918fa2b945fe41cba47206441c185f71812003c1b285d317be302c60383630b0a2c1c0cc8bf90de20a6c2ee850512c2173463e805a832317ec91c882b048e0e0c1b28a55035a302419085d3020626ac47489a722d626948b4857906ca2f7c59b8c0b178e0d8cc5c87ed010e13440cc87bb053603d4378896105a6177405991c483132cdcb6a8bc6816317dc4f6407380e62ce40c48073016260a40c881cf0cd205e4ada81cb1356277447489a51316247460e86691836174c26885790bc6306406c874d146a23045e485b101e6092c3c1828102ea01f40c5869703ea0c6460641cf86ce17e4a6f925b117e17e41c881af90fa589c1028790832301cc05881890cd205e4c1495b5039615e4007828528621fd40c881af1835072e4428102835f05e439485790bf626a4462884d0d2e1e94276859f035715e48604191850a0d9c6e88b09161e216c04e81912de20224640418980e62ce40bc8073016217e4c14898103122f8460c84251839062605881790bf201cc0d79829130217ec925875b0e7e062412381ab0af203c439080d909a20ec45e482870ca6256a0c4d24b0e7e497c60d8585031106ce0d98c1c835f01cc0d78b3883672f846c88c18835f01cc05885f90bf62b4406896070e7e05340d5c5fb03962604123857903132f842ff8c0c816302c40398189171e16045c5837d0eae110a0c4cb2f183d02c603980b1031256d40df4189831219a20c8cf51195906260e985d3020626948b48188816361c4039897930aa02c20c1c1f51a4649c20c0d8b917c102c603980b1037e61c44bc818106360c941458bc903061ef486381b91621060e2fd885f10c643042c1857903065e341234189a8ea307a0c0c0730162074c0c08189036a174c3b681bf30e225e41c1883f0bf606ccb828343032207dc0f981ab0b36024c43683a50fea5bfc34696e10af2091a0d5c06d0bf61d2c27c818323fe025c0228db683234afc0d5859b10de06440d741ab8eda06ac0e482f8836701cc0588181031217ec15381f3039e10f42cd886d036643b42bc8247104647a4727443d8bf61d2c27c818323fe10f20f9c0730162074c0c08189036a174c3b681bf30e225e41c1883f0bf607cc17c80930b3621b43fa83a50d1a15e4123908d08f11a368a39131227e42843bc8d0e874b01cc2fd843f08660e942bc85dd048e54ec8468114874b443489f90511416447a17cc5fb0e9613e48409139048a3f9c7ca42a7a57e076c0d5859b035f21b443784552a720fd453f41ab8bf613e46d08182831302c42fd86d10e963e7a0c0c0b10516426a058d87100e625e405882850706375c0df8b0f013a26440c1808d1dc102c6c38807312f202c491c81be81ff07bc691937c816361c40398979070617ec05882470bc615e40c0800b01fe074c2e98601134e45ac0c4831b064a0ea40d58c9b139e4bcc79b8fe9215a1514868418983a6174c00581bf0312295414386cd06ae348c9b381af008200fc022888b12aa22320e9c7e3171906be36689c3257e2c140c184ed08a506264c889b126ce555c0d78f352e9221b4290859b013a2c140c141818bf602c412380730af206fcc388979030206240e982870d9a407417c809709da49747d387a326fa1a340f741d38bf6091c2bc81812ed6074c4c8418186360c941d4818113224304814886320ce431c0c58b10831301cc0df80b130e225e415382870d9a0be40c4806d012e13b446e418983de273cbfd818885f31b3414389c303ea4afc9be9367160a49740c142a780e606044c882a7013a0254365806d1b390a9e03989910bf602c4123857903a743b42cd8b2303072e145978d06816361c40398979070600d484689990ae602c400680ff03a6492419283a5075233544c889cf30460a9c0c1973b013a1b2c2768a9f1ee1060e001941d030502c64cc857330e201cc4bc80b1028626bc19282f92ed606044c888ad0d96216435982db0ad902c62fb987100e625e41c1814901620c941d4930f19aa0604b9d8990933361c403989791332074c1d4858f2181074e07f9249001661c40398979136a) (q (ReplayFast.packedGroup 6 0xa761599678851701cc6008ad7180d09c690f8b4884cb1f2c06842578b02178c59c8b4904ae2d2a131cb4d16722cf456b8b4884b32fd46398d9118f1032e2c08b4d168e2d242bb87fd019509562688b8884a7302451d8bfa84a330bcc2a8c2084971d5c3a48b7a8197133c065424998e2139c5a5424789a22d2a0e0cb4b167607045a4423589a22ce210dd4750549082e4078248840f0dec2d741d3a2d600b6617802d1855073e71e886a83871444244417f8ba631d2092c5030ff64fe2090c5091e59044e3fd85030c3a4fe202bc7011a8900d61548073006a015c37c98288223166cbc5405780ae0aa403980350bf628940a640efb10e12cc6548ba5148d015e0bc85fb029a04444d68035055201cc2fd8365064209ecb6b81130f2a015c24c825b2c7e03bc0294057855201cc01a85fb0642044c09287e9022209ec1b296d7024226b402b80c0822317ec0a68035055229dc03940578bc615e402b86050c02226c2c04057934e45ac2bc811100ae087c63c8bf5005a31ca092c7e9071a17dc2c78a310692016c3ca827113d9044e3f483d71342044cbbf859b09f2340a090c365071a0a6ca6182d505a65b0423f40fd86da229a070c2011cca1c5c27d40bda262400c29e911a80ef101488e405781fa30ba01ac2a900e6015c01a85fb04fe053201ac179006a0aa403980572b8617ec0a68a850a7220dc15480730bf615e4c32895b09da1ad428186530179015e0bc85fb00ee053402b80350af21ae203bc5fb029a0aa4039838d00ae01dc12983652c9a09ec13b89ad04ba034412c803502860ea497f83070f2a299407081d321cd038629c88370bf6167c25f8447085e038434a86f1038501de03b817881df40d49e68d9e80ef015c01a8539055201cc1c685fb00ee0344a1882550ece241c1b2814c80ef0aa403985fb00ee09940a6407780ae00d41548073071a17ec03b81490b861714077814d05360d94128830681df0aa403985fb029a09dc4d6857901de02cc0e98605134e04440bf8e3481df17ec0af86f101c212fc930874a81c315e430289a5134e45a48b580e10ba62234198836317e2524c5fa40e18af218144d589dd134a45a463c946110863234a478d2e80ef01dc092829b00ae00d41548073071a17ec0a6836504ee0ea41de857916be0384a14931d05961b7416985251cd5038614d89ad0436225c0898f6b000609440704077806a015c2fd814d075215e487680350a7217ec0a6836500ae0aa4039827707525b5c09580772cf6326cb1e80c726fe26b42cf8247088e038681a805280af0aa4039805704ca60a205ac6bd0d920e9a02bd829006a14e41548073071a0d9402b8147016a492ca1882630ece241a05ac365055201cc1c6805702860eac05a82010a16299c11a82a900e605e40628d28816b26b41b282a900e60e3402b814301c2034c1d58a8525fe1e5401a80b503ee134410f8b9916c61c2c5ca40b582f200d42bc811325fe14e441b82a900e617ec30280b5134e26ac474812101660444077817f810e014a090c59f07ae177408981211c86128425287511a050486089838d058e0ad40bf8dd3250e1cd202bc365055201cc1c683ab150a00d429c812110fa17e492594310932015c3b387f52c8e045c64d96ef25b2061416c81090af204e42f188f311ea262c4d4854b0b461802090c179055201cc1c6836507560484100850b0e5e593434e4121935a0aa4039838d150a00d409081490b86073c0e9c1f709a2087c59d41cf8af20aa403985fb0c0a26a447a81cf00fa0274b6d813d24c2057c084824b1a8d073e2bc8605134e45ac0e798ad2ef2081c06381131f59073eb95898c8243178c29c937f2c7a326c063972b176e160430089a7022345ac4c640b5a2963f3489890070a8a13e40968e4080af0d3c14d80b480a72f6c5eb870b178900d6c14805703a660a4154807300ae09fc1b2838d0bee00d42ee970b04ca2a1409080df01c2050c08892ff013a1e54089820b07ae478c3f887dd05720b1c30e928700a60e9c0e787a3120a4f04a9e41cf84fe0e3424384970a3a001c1a99708824317742fb838d2ed20484093809d2ef20d4c10389ed1286044c1eb91e30fe21f74163861d00a609b424392370f45015e02b8035039d015e02b81cf935a030202bd829055201cc0e7805701be0384088874b04ca027415480731e1a050c97f90030f2a044c55742818a0a177465384610979015e0e785f708ce60a41b282a900e60e342fd97690242099402d809d0db61d2c4f68f0d226a3e542318057128600a410583d71ab2156458291072276446c32283c50cf64bea0e7c2a900e617ec0e780df01c213e4088c58d2f46082c08841cfb0520d9415480730bf613e4090c505071a5da409081270bee16340e7978d0416385c94387dd074e20842ab427188c6250a088c111004d09961b28a2e84971aa4bcf42478796086c93084a308c227acbcf87351a06188432a81130222272444b97168487238c0ce421b840e4e9a105c50529d907de2678c7283e73fa41d48ff283a70624060401988ce00620e7d7a3057a5e320e1d3f9074d029e1b280a6835b3e043d141918b0a31820c4d23902f1029e18f82872ea501ce0398bf73052029c0398189037e2cdc0c88ad9033619a4605821f04e22fe20cdcc0b180a2f7c64c8c08831305e4c1480a700e6) (ReplayFast.packedGroup 6 0x178c2bc8c730c0a03643a689a52a5236f48f080b30de2057a0d5c02d169905f62e985e7057d05be0168c0a82cf0d8458f41379732368c5c940cf86d605bca6c8e512e05014e6f08c1a805b60a40b38053001e033c01686f9035d033e3ef81ae805b00b402981670bf2080413b8367070a21f40678b09117e034457392a910b2099c3ed87611791033e0b3802d00a6003c06085e3035609541b387ab05260904442817d0c0626944d589a9126223a44b588f5118a05e42bc82251832306c0ee8c0d1006517cbbb81370662033a0eec20104ee5a1c1c2980b05ae07745e4422586ce1eac6868d11044a0b7c67c968516020b4408487bb1a0a0f2c6c04225840209dcb43838530160b5c64181dd81661c220d7c3670f56080413b968710fa50c453a8ae682fb003c12b80c080a7077401a802d0356014c0be870b17c105f601a8c1880a700d460e402d8bf200b44c08178805b08942fc82a902ce09040d5887d02f2014c4a79607117e496c06880c10fea1cfc406802d06ce09dc10087ab15ce3e3416f943710aa58ba016c4d10af218144d3916b02fa00b45f1417d8af218144d2898b0bc604744bb813680a705e40b382250bf20aa41c2887d00a60d9c33482010f5615e42688605134e45ac0d785d306c2222c44687bb0de22cc406280c304660b7c0be962e84670a8411941af82f2059c0d584d10af218144d488c511ea26ac4b589a5131609dc1009687069e178c1c28c7505a231342ee83cb055630bcc0582d717b602cc671405382ce08940d58053035e13442f2825280a731d41d680c10b0a13445f98c710c0a26ac6e68053090f09ec23cc5fb217643042c684f8875b178c1a783ad132a36445f843ad89a215e430289a9118a23d44d5896b134a262c1a785e302f22fcc63a8dcd00a60b4413d8c4d0bba0f2c1558c2f0632426a155cb012d0a05d43dd8109157108962fc8a3d0bf20aa40b38179075a0d9c33487ab0a82581c45f925b15ce034416f9437101a0aac11243ad83562d1c59a870b1695094e12988d517e10d3e638899518dd0bfebcc819f00410b5e10083670f6e2cc20b3c16703bb28ec0bc4167835601cc16b83ad02ce19a4060894f035e139c1298927180d06be637858529f23894508416780e60b5c1d685d302f217e417f81ab0af2265408189a5135626a48f0893111d2277447a81dd2c0e22fc3fa834f140206bc5ef8bf91612059a0d7c3850bf2581c45f87f524b6028c0d78be2869f30140518c2a83bb17e443e8c6f180e177427381dd069e0f2c62543ad82f20b5c0d584790182253c63a8c090b0a09241d68c7088f305e42fc82d700e606ac2bc847918120924b0388bf0c0a30bc3fa89a5052a0de408e88cc88f315e443e8c7518e230241248605134a26ac4d485dd23c223a44b589dd11ea23141688c4d07960d3e3a68637069e1e04059845b0de25a942e643ad8c0a26ac47489a523c217ec3a68637124a25041a742d780e617e417f81ab070a0b5c4a79607117e496c0608b370fea2cec1bc811d230a24cc8b5898d035f0d9c0d742d7969606ac03983ad0cd20b5c59b43ad932a2d220afc15f06a31d346fc42d18112417c3518a9b0b9d094e6ec94f8835f17e40d741ab831211e4ae1960701a21cfca1887f5129e0304168825305c60a1415581aa84a701cc1c9817906a2094c59b8bf909a2174c09b4351875a2cd459d8351166511e60c495c300e6034439f94310fea11e4060866924be121c5a48bf118ea301c616835f09a212ca243c58513f230245a58bf30bfe30ba23cd5c300e6034439f81790a6a1ca42ab817f1692301c08180d9134a121c8f08c4b08f20d3a2abc579132a30245a582470c0a03644d291e1069e2afc22d8c7d189914d6ae180730af205e4068875b0e7e50c429a817f16922fc460384d101b217fca9481dd185a02cc62584ed0f9914d62bc899518122d2c1238bf301b217fc6178e472a521ac404480b30e425a2c62645259d7a14fc7558fd703763f4a25dc57915be12ea28eca4f06ce0e0413c82011b8e1ca42ee8df1018a12446d897ad06aa0b7c4dc853489f712a408e893911ee61b2271c4ed09f50776044858303b912ee2f184e30975142e43b8bc089f71b2c2cd83cb163218d209bc11d0af2178c09b44bd89ee13e472895f6896721cc14a8379092d12963b287cb18c621a2251cd43075245921d6c579075a2f142ff8bca875b15e404383ad052a04740e843ad91a230ba168d5c32c0e27c43a086bf0bf2496c068875b28621a24143832514e6323c0fa8d23075a34dc168435186a21922168c86d10de199432341d185a2074223cc45b18f904de5668479134a26a406a8931131623d4174854b0a9e04dc09d85010102186a24bc0d903f616d48c944878aea1f9a23fc279238511f61e89638875b1e843d2875b075911e62f18da4887b1ee4a18442597e630740b08bda877b1d7c3d143a5981662045fc428b85162fea1b2c3df21590d4e2b78740869f17943fb41758afe05d21a4c5e90c710c7e1b283bc823f17ac08f42c7ad5a0b1a18bc7210ca50c2e2b9872a860f1e1c70142efa4720bba17fc2a900e50be652191de85a7050c17f42cb8bda236a163c59908f905ae328816a857b1d246a542b990fe1ec201cc039062d0ace59c895116910a9e5ac8c24854b3d0c85f41b383662ce2108c1610421))) (q (ReplayFast.packedGroup 6 0x49745a18b3f07860f7c86f40198de200620afc00f0ba6032cc1482130bce18044d2916900e605bc5c8815f025203020b7c00f0ba6032cc1482130bce18044d3916b056625441b081990de200645f88a0118de00b40df80731116134413f87bb135223d4bdd8bd916ca021c0b097711a9241240848d470139057e29c800f0ba6032cc1482130bce18044d3916b056625441b081990de2269400c8bf1140231bc01681bf00e6222c3dd91690bf62e4408b84bb03ba312a00cc02d037e082c039400f819660a4039802d037e006418d800f02be09ec21297bb2061057e065982904260064007831b005a06fc039815f02ca1b8463882490fea108a0afcbf317b65eec5b2400f863600b40df8073001e08041b3820b0e5e1c740d48e4b0c2a187c169830c8033032cc14821318ea05bc00c80c11696179c03992490252091c0698605076226945ed91691721006663a8019169601cc1d687fd17e62a745a5877302fa091c2d2860502be26944d487bf0f8e45a48f0898b118a268c16585472eee1f0c1ef84b113820ec4357417d8ffa0d7c2f386010bfa26944d389a9067245a448b88f5118a268cc0297770cda1efc3e3874f02f905be01681bf0bce01cc33481a9196a185c069873f048e05ba0d4c20106ce392c0d48e510415084e0168c7906c2059c63b821304373ae40604213805a31e42e981bf169a01cc2f18103134e45ac44686f10416096413f925d189e059404496ec841736c410941678bca2b820a0c4e71325032e0a080cb3052615410d822504160624119816704770dec2f3916928b622943a48c6e846701cc6158be3185a309c2738605135637342438bca8417615410d820b0312620461582a314590896c2a821b0cd25fc41058a2d134a45a4a308d8d0e9230aa10dc5811e9d059e4d28a2c819760a40c480cb305261541b481410bce177c43d80730436059c1128c5f249204a451684d101a626941d8916917222f5a112c0730482139c30289ab135223a448989dd11ea23140fb805d2ca256dc63041f78c0a26948f085e7044a14142fb924903ee1732112c07310ba2f4a0b3d85502f20da42ef8225151e2fbc637835f0ffa28b44d289a71352057c8b4891711ea23143dd87bf0f8e524c4d1977711321f0c19c87530de227040b3422586d2615403984e70c0a26944d39169125612045f8835f292e1d248d783371b7a1fd437886e11ac62f643dd94d483ef034c22d81f6843701cc10d8178819760a4c2a81410bce177c43d85810c0206244d28b4723c2032c5a185050bee49242e680d308b6133c0fbc7490971032e01680ca8283177c039802d169a0894c2a8189028231dc63981f7186218144d589a9118a08cc5fa8dcd17ba09ec11d847918c908ee30289a9118a23d44d5896b134a262c01681bf0bc60b4415583cb189d08ce01681bf0cd220a48d34225805a06fc5a68c4113a631ccb568de318ed050601681bf169a177c039836930aa062463b8c7303ee18144d589a9118a086c5fa8dcd17ba09ec18c819f02821fd4425884d0f761a5c07f8898843721ec3988213870e08041b38b3106aa031406182a10f2a457c01341f7805a07da0eecc7d2d16280c37541cfaf46552cbc641a78bee05dc06987d30291066e78993b1223d05f63e188b713822734386816782ce0abc109416795ca5dc4357415f8b0a1ff442589f513fe45a44c5897f1346040c30284ab0a8d04f611e89f4821b08041c386290c3a09e410083870c5211fc0d481a70c7a08da039c1dd027a086c0b38383005a06fc0af8073055230242e98361165a269c2ee916b11161eec0868c010b1e4234282976d12d22dd2086c13d02ce05f40af821b181201cc2e9836103ba2cb44d3916b11161eec44686f1135625ac268802d070606fc29c8579074a0c6c2718bfd01120f7c086842082fb057c10d8c090ba601cc1b081dd165a269c8b5888b0f7626948b484d1005a302c09e8167037e17ec3b68c0503361d248d78ceb154a1fd45fc8f75063605f427c913882fb166c0e7413d82be04f4603821b02be01cc0be8c088437059cc2a815f180e07740af8167031204f4268802d037e17842c28c050e925f8c6de41dd82be2cda0b7c33b143e268a0b3c02d037e057c039813d0bce059c1ac8377300e251c4a6916b12fe05bc60485d30c4e180c2b98583097e22aa0b7c15f00e604f40b39807005a25148b4821b06ee0d640df96ad0516301c2a182f309922ff20b3c15f17f504f60af816e821b0efc04485790c0a26a447a89ab11d200b40df84bb027a04246c093550b8204320afc15f165e059a0d5d7a124aa25f20b3c15f00e606ac0ee8189005a06fc2f38581111e18043018573097e51d450c916b1d62059c5a541dd82be01cca3a8a211196601c59e41af9896615462641ab8356057c1be8581035e1d5c2218669114228648b5823b131906ae0af85e7035601ca0d7c5810af2193c5a341ab967a2a4c5a3415f80e606bc44183610356057c06085d3110600b40df8827134e26ac06c916b11d205dc4458def189d057e1b085d3005a06fc4ca810318ee269c4d5815f01b245ac4748177189e13b444341af805a06fcc1481af247231e20d7c02d18f206acc14802d10f66154268815f035e3df430241af89a200b40df89a523c231cc2f28c6501b217dc1a889ec82bf134401681bf0bf6) (q (ReplayFast.packedGroup 6 0x50c0a681470e86175c46940a58e4646ea025c5bf2f3203241b3836b045e09d40cf813f03e207b402580a5063a1a5c05980d3021a31645a58c7109be23aa086c3570e7e04346378b492906315a086c0070e7e0d5c0b78347016639c43e2810d02f2315463385d52da2283446285f30bae213c2e6857f0a0a03020bcc0d30e022d0426988ea82df2ce46099483183104361ab8889141a231442788490afe1fd406081290e85029618e86970e7e30fc61d8c35167a303c61e85d50e02137c3be895080975e643b180c9045e0d9c2df80a50e7e034c13a819f253a560402581f10f1a1b3ca16810d02de30ca086c10d06ee05bc6219747167d05be59584c1099a2d02086cc5b189e130459540c98b7e029413a820102de043411b804901910436391810c82df09d4bcc85bf033e08040528ac319da4a74ac0893f02e2059e9c6865503e1057e1008a07235505068a38963229504e632a938c824b21fc44083a682272f1405d8bd0821f04c47f44103871e50ba065c3412469031e1c78cc1105e3822055c719061602ac2618411221102ae20e989080e73b4c84980eb1e7901760748f8880a71fcc39197ac806b0d6414e402d800e02aa011c007021d00664c7850a801f07ec52d4007806a01742f38053003201ccc14827f001e00b459c8be1037e06244428c1d06c6031c60a80cb0c06269c4d5916b11d225ac0c0888d0f761bc40818c1b16ee49746068c111b8605dc39f84b1000e1a5c0114103805a06fc0078b07181a5e349248c1101a605da065c00f0469031e007805317c260a400c8189183a0d8c01681bf16720174039827f0af2087c0cc8c0d0de2031c0b2925d2dee2f22063c00f305200640c48c1d00a6221408189a722d606043dd802d037e01cc02e89a5131645a45f083630af20664378821f181a14e459c85e704fe17ec60d87fd03ba30442cf83c301120f7c1a48eff022e2e4404e4053801e60a400c80730cd200b460f81bf043e1ca41058c0c803301742f3982900a6174c441800f00e600b459c8c190366139c33481bf0c0615e410f89ab181a23a400c405d801e00b460f4053801e3074029985518361614007805330aa306c1b48b391832139c2ef887b005a307c2f38073048218144d289ab135245a4474891313ba23d4462945b181a01745e4827b1722067c0a1826d2fa207da029c00f16723064273802d181e031c02981bf0b0615e43f08c112f1a3052063c02d001e307c6078377167230640a0835b10c22f8200cc1a9196a185c069873f2ca2227c4298bc8801f05e406585e7018e00640078573024a174c1b081390af219a4060815f0226016c2ee8505165a269c8b585f7111627b43dd8461151a3a12089c57300e613b41e5978d2a4a1f943eb81131139057e0af858317ce3644624415f8ba65e343dd84d123da222a09cc00f0032031c0658179024a15cc03985790b0619a40608b3f0a0a2cd41e5978d0fca1f5c3858b4709da25f40d5861d2a4a5ec42818c94824b15cc03985790b0619a40608c4d17e60f2cbd1978d02121eec3f287d7027231c4276861d2a4a049444e413986be141490e954d04a20a5450a8cea819700640078179005a2d3463c85790b06174c1b080c1189e5e343dd9875104d031e00c800f0ae6031c2bc85e70cd205e4585835f0b0a05fc63a8b490b0636446258c6f09da2c4c58f4019b0526154c14800f0032062406385790cd205e40c88b0b06be16142c18c4b185a0a5411d8929039d031e0168f7c80330064c14836910f6003c2b985df02f22b2c0c88505025217dc2e692eb08c220c481540198af2003e00c85e70196003c03998290272174c1b081990c021bc44d389a922d623d444587bb02be19a406081790a0a17740b3858f2eda2dd45468109257e013c08a801d018e05bcbb8817d06f623e4831417d97c62f2c13d82a482df01cc59a898d04fe0a920b3c5e70272174c30089a702f20d848b5888b0f760304bc68951135223d44d588e900e660a41c081c1034e312a0afc0cb001e006409c85d306c2179c30089a722d6222c3dd8951135623a44d2916903321bc40399829005a14e4a308b3b185a06fc0af881703a609fc92e8c2307860d920afc02d037e1bc4039838104020d9c6d8835505be057c0888c2282bf1bc40398b31016623fa09cd829169630bc10f866901822fcc1af8139048e181209cc13918ea163c14a837b005a06fc2f389a5134e26a48b4892b11ea228c0e787f5035e1f4c67e4139805a06fca2d89b3143e1eec4bf978d0fa2313200cc0cb001e60a4039802d18622d3463c816706c231dc00c866901822fd42c78a0118e609fc86040198ba600b40df8103023a269c4d484bb22d623d4627888b2c1a04e2007c0cb02be003c0be821a801f00b4c1480cb0426179c007836103321bc40af80190ba618044d3916b02de06fc18d888b0f7626a447a807304fe09ec0c197bb010e5dc408482af2bea027475d417db052003c0af83610196084c0cc80190ba6179c3788601134e45ac0b78539005a06fc2ee831b11161eec4d488f5134a262c8b4807302fa5eec10484e307860274b6a8bcf01120f7c781420983065dc4157902083072f145008bd682fb0c6c2f38073070e067c3708b910fea045c1278d8d0a961cfc27e826b151a08242cd849f030505be18d8073005a26340df827f16ee) (ReplayFast.packedGroup 6 0xf7c2be80890842611423b8f5e833f05fc2f985d70c26052c5f2817702462fd40c48beb15ae2fc459a819f0ab613c45f18be70afa13ea0cfc17f02962f940bb812317ea0d640c1418983122f8c094817f02962f940bb812317ea066ec03894522d2066a0c4c18917e605fc0a58be502ee048c5fa858b0a0a06a4156819e835305fc2ed814b17ca05dc154812317ea045c54687e117e2601c3ff839e833f05fc091819b17e906260bb817f02962f940918bf506ee630c4a291690312066e51387f5059906260bb817f02962f940918bf50a0a162c0c48bf12a9a2f8c14a83773186251c8b58945126245a42eb8359055221d408b8143028a2a343dd96d10b4216a4a3a978f116a2f7c39f819e831305fc0bb812317ea052c5f283773186251c8b5894522d2162c4a885a114c652ec5f187f5064505de0918bf50bda05dc5f2818906ee05fc0cd8bf32036298c5f18399128a45a4a5e94bb17d61fd40d3c58b0645066e4d68be0831305fc5f881890be6321c0bf8bf1166a069c5f58be70afa02241ef85990335069e0bf8bf103122cd40bb8be502462fd45f088cf17e6406c2f98a531c1e164c5f195cf2cf22fa44a289470baa45a48f0916b2da2611438386f70bda117426394bb0596201c3e7418982fe05dc5f2812317ea2f84467901b030745845f74177829605fa091c17f0296048c5f78be5166a05dc5f8839d12962774068873f1a562f9c0c48bf32036060a0c4c17717e2048c5f78be5166a0e744a589dd01a21cfca1887f5072205fc2ed85ad0312497c5f5857f0dde1eec44886f12c1106265f0812317ca05dc1ce894512622f8c1b98329052a426cb79828c830705fc2f9948317d2175c2cb8c9682ef048c5f78be5166a05fc568881d17d60344a188be30e7e1fd408e9159150225245f088f5119e2fcc80d948317d22ea40d48be682472cd45f2817f14f22f7c2f980d9073a252c4748177190e2f9a086d431102603443448e1d0e81001e064827f005a001c0648123035e062413b818307520434bde419f83f20cf4234410d875209fc0168277035e5144a70827f03ba060c0d3819f0e0604341b48d6283bb06bc13b97c8800f09ec143814b005a001a0e9c57f300907064498c5a837f2fa43818c5883672fbc5868c54833f2bfca7e819f03061c140d341af8046057a0d5c693047d06a62be986c800f001c5bc41a7800e2ee20d2c00718d5067e0038bac8333001c2744197800e16220cac007185106460038c5c8313001c5c34183800e2da20c0c007199505fe0038bec82fb001c6364179800e311a0b8c00718a505be0038c1682cf001c634415f800e2d1209cc00717a9048e0038b56821b001c5dd40c9800e300a063c0070192031c61040c9800e048c618887d021a30bc1c985051852162c2eb80c911ea2b441c88ca7185a2cec1ce894722d6368c61284630502134c4f4852f0f760424ad8815d24f22b94378870318462f8c27592c925fa424a091c10d04c230ba086c10d186226b46638c0c821b001c43d85051852162c2f785d7077628cc2e68101946e1b9464440c9819235ec61040c9800e031e0a58c2880cb1cfcafd40638b2e14ca025d63907ce113a010c0692cb1004610681b5033e16fcbcc8275009603240af806307ee019409181010042004411c81f11ed24e3432e8449087e10cc31284bd01be4e3431f8f6924061974371834304820b7406380c1021a04e40b39295032e23ec4a9857f13be567c7d493bb209d059e843853d1fb6266c7e941398272065c83d8faf025e3f7209cc57f223d0436086813902f243f209cd29511f6254c0b3853d02723e8a0b3d1092b3e412a09cc53d10f23fe2086cfb11fbe04bc841401184ea018c08085bf2f32067c02580c900ca057c008817301be1d0c086879481bf037c44b4021af32067c13a804b0192018c0af801106860e1c74d81390472078495a8309004204a44b141018b7e5e647388275009603240af8347033e018c03281230f2a13dc0808b9c8247067cbcc827500960324031806502be00441b383470b7e39c406f8795112e1d0c091816702e60434080814727ae0532091d799009609d4064815f033e018c03285bf01be225c3a18689068657541b381eb03be08e49c692030cbe031c58c8597029901960b8809302cd004613a85bf033e0c743688d230021018e025979904ea03242df806300ca1a0474d80110da5019602580c92f3209d40af80630b7e067c0328231034a3382032c275009608e490b817301925e640af806306ce08048cf85bf070e0194ba1809680cb0d1c738819f03ea0c740a6814701be1e5444b874325720434080851509c1018e09185bf2f32012c13a80c9041a05c411c819f271a19540f880410cbe18fc32e86e31ed200a4a1681b504820b740a1806502de05f481d927311f645fc83b81952872018c7fa417d93364dd44a9917f02fa4a5480f417d82f2406496d8fd482f33f14890936f207d05be114927311f6240c8bf921502de0fe420783c908e23d4a0b7c16f21fa3fd496d907082df100c982907480cb412493988fb22fe01940bc930502de41ca0bccffd222e4b6c83c416fa60a0ff483f406593363fdc839806521f1059e0b382388247032427a410d8d12143c091880d1065032613a804b04025e642df819f070e56a43ae80a50c3a18a41b38e71024a))))) (q (q (q (ReplayFast.packedGroup 6 0x9ca079d855029902deb5888830ee602dc00e878b30ae053205bcd950bb6166446f4065b18e3eac0a64035806a31340bc80651896233c608814b18660d6405b8c4901e6458462740f382f201946258035189a052c61988cf18222b4440e9431188a382c61140b780ca312c0bc8035189a02dc0fb8c44816f00d4626817900ca312c4678c11029630cc2ed810d189e0ddcc618945126212a461180818b32156a032c17900ca313c0408c450296574c6194081806a3134040836d00ca313c0bc814b18660ddc43d839d128a45a42f68ce928ea228c6118bfd0fea0e2409492490a3e097c7294081982205e40a58c330102308c09480650336313a040c065189e05e40a58ce91865019601a8c4d02f20f0461985db2862034459f87f50e7e0e744a5894913ba23140328c2324be31142bf884b0f7608644488c490de216e43c084df1885019601a8c4d02f20f0461983910b5a3044a1887f51c3604046224035806a30cc0a58178806b019405b8c4f006a0dcc92f8c22806b02dc627806502f200d45fe8ad11896162c0404035816e313c0bc8883231a29e46248d990736310c4a3916b00ca05e42c585ef0e8a308c28285d914f231241c7887d0b9a118c14089e923e61eec08495b124f200d43818c1123162f9a040c065167e14140bc85d7016e313c43e85ef0a720e442e6845b01b20204624814f256229047388cfb1f1d020606c922312962774474894523c224741ba8d992ec61d3426980f3049a1d1c25b88eb010207f44619572816f02dc441918d03d902de05b96e717f902de05b8c2302f201941c687ff1896164c3fa85ef167e220c8c691611ace312439f95cf1886284c5f3847f046e47fcc1f40b7910646342f681df0fea05e40d3806582ea310c05b8065189e016c62285eb167e0cfc5fe820102b6312c56b8a631822006c611415b80ca313c0ba8c43167e0cfc5fe80b702d6312413c83c302f231142f58883231a16640ad81de82eb05e42f9816b189202dc0328c4f188a5b9c5fe8a3918222b5c5458c4a82d701946278883231a458205bc065189e220c8c680b722c2312205bc179167e01946278c450246284c6218cbd0ffa324c6254065816e05ac0918b3f02f229e45fe837524462514068891d00c905ae59f8179016e29e45fe8375188a220c8c6816b189615fc911894512920e44a1880d1123a23143fa873f0ebe212c06c824d0f8a07e43798c1082d705e453c8bfd06ea2074611811d01b20e544a2943101a2247449887f50e7e461a05bcc4510fa2cfc441918d02f231241c88175107e20740688c2328621cfc3448373023a59e43fa8945128e252c54098151262245c8b589dd18220b9c19e8293053202dc1818be6816f1c0cbbd92790efe5e9405b81b902d505d60bc8c4518922cfc2f88c4b073a25144a5898b13ba0ab409187030c9616842d181751846134c2aa8780855b31140bc8c4b055a1f14608836b07220344a18868903ea241a156cc4b0afe05e41c885f12a1e1bba155cd5507b50a5e04a809d00de113a085c66307de149c23083da81f7046c14b810b0a0203ea103c74d0df9073e0ca814d02be0e0c41f802302fa05bc145837b052a081c15585ed1146286451091692c821f14495893b13ea007417381cf022e23c20e7c29506f616bc7068171039e05e2155c17d31020642103c02302de05f419a8361003a33ac50d8a1d126a248c10395030191081e011816f06be048c1b081a51aee0b7c00e887b052a05f41bd828b05ca062c65a80d3040e37f40b8845b0bc26022151c01d0ee600b2150c3692f8501d603a8f36853b175402b94531b4506360ca818d01910a2e0ca81670ffe05f2130c0af06a9060611f82610301007600e814c842b203cbda833303bd00760d289ad04f65fc4091819502de09ec91c826104f6057c91c836910f60e0c10a81f903f60d5400380c905be177ca78889505721c4c38f94230d3a00740a3944e842b5a741af8215247205c41af8295122a246c4b688c92c22364c2d385a9019224f4ae1837b02f909ee0168b46846f09e48fa423388ba131c23d423183d61b6a03bc231046601dc11b8efe84ef4824905426b8c4a28aa133d0c30eee4312130c15f017605c212cc20d0381095e1278a5684ab19e49bb425398421ffc6204251847e30d2127c9e9009e45c2124cfe9218204bc7de42478d6e288a11fc0bb024508f68058f19025a3f4211dc23b1d3a3e1c0db8f78847708ec74b81b91d2908ee0de8754846f08cc2018f0e846b4124c53985b1d9108ce1188077083210047804077883a106c03b42318e36604420f8409222d08be1b584da84530b6414d832c844b0cb46c4832e843f370486e421b87161372109c3412d5d08161028d9b164a29c2104c74919e908166cd820508220fe478042059dee101487e41f7919e164c2ed850512dd04062ed858b0a0a28cc1dd8101194d07d62f8834b04020814737942e83db17b40efc3772a01077628287e106e255ec4f441a98bb6297a0cfd3ef093206269b18079272a587a0c1d0cb1d4a431a0bfd24f25f22a8a0bbc59d09d60dc2091c17702462fd40bf814b17ca06245f58ad717e216640bb817f02962f941ac812317ea060c0bf817702462fd40a58be506ee067c5f998c3129625ac4a3916b0be6175c30984bf03122fac59a95cf09e22fa40668be70baa) (q (ReplayFast.packedGroup 6 0x506c10c817c80a7057c02981a505de0aba029c1af110603841b395c30402024c725816702de014c6b540e383e2020427684f102c202440708a4f06ce5c1407180b302e606041008c9104be166c0ab418182be0e0c09c8087031a3b149f5957f26f63b5c75782271dbe1514060417383e213c4276809102c2038407180b307060d9cb828a4f0d9606bc21f844908665ec43ed9637270e108c0b982390f1206042fb983b092a18f20c0d2552e2e5d440a44173813e010c0c38865261e189431097691079038e0f884f109da02440b080e1149e1b2c25f8773035e057c0719065158605ac6768413003a59b476e80f51d46239c4b8859b02e208cc76d8157077e1d6409584550aca3b7a071c3672e0a057c1d08139010e3a243ed9637031a3ce2070c1af02be03340c0813902be05bc0438e89209a35fc091409189e20534278809109da03340b0815f03023d22048c4f109da1dcc0f8809107020bbcae180e11bae004400e8093851606540b3817d2d7a05ba048c4ed09e207c40af8091063205ca048c1f10706375c2788091039e059a048c4f102be07c41c18dd70886032427680d906ce0a0c367887d286203443af875b012610f441c87b506aa080c7c781b501c6050c048829f02ae3fa4770843b025a3ed47dd8fb7081a607a0f8c4f1029905ce171817101920cfc0be40a78b2a337a049c36713e250c4053838510fa13b48b7908d014a05cc56181f10126236220fcdd7166235cc20f444389e206ba212c37d05663bfa211d63f093200fc021937f1cbe08e2210c37d1e25107e066820115e5107674783231d21106e77d83491e05106678c83c91df5105e7458e8d06923a3a104cf131e320d8c7814151841233ba04cc5530eb6026207fc72901fe068c281410f82a24ffc0878ee0882b10541c382e51da9105676c83fb213d054685683651dc1017e0a8867900be1b7c48489111c424112208c06f267d0a8e0af867f0545103e02283db0c424e6a206c6450ce247744e0941907f9102e04789c707f9101e16082e113e50a5e3a48a50843f240410f90db0a8a43aa10fc53d043d0a1e2788406850b0a5c055416182c2052c0af41618296058213fc57f2bc90586143813904fe10341428161024509fe20682a908160a1413f8287081e58ec20984112f62027492a97a3270e0002209c087027110466a48eba881f1034154840b050a0a1c276809d01120ea4bdd8eba881b06bc0b7440b850a102c066823f1215102e0a58170881316746f944078b2232ca201c2c30805101634598ae880709543c243efa7b214c434483ee880329f41ce43ff8dbe14321fbc4df0e02523a004c5d70011042e2f7810b2915023e1fb808e87fb0fdc357419987ee06621f1c3f726e90f161fb83c4832f0fdc0cb408387ee0f8a01ac08300690fee20a803487f31a9c01a43df882e00d21e4c4130069022e0458034810b021401a43c389b200d21e0c4cd00690ec62658034875b130401a43a58b0e00d21cfc4e500690e662088034872b103c01a407f80fe00d21c3c41b00690df62be803486db15ec01a4369881600d21b2c40900690d8e203803486bf101401a4353880600d21a8c40100690d3e1ff803486970ff401a434987f600d219ec3f900690cee20f80348657107401a4323883200d212ac6a3006905d62c5817483bb162c0ee40578baa015a02fc05f04a9067e218819e814b0a0c05241a9835206ba18fc5ad035d0c4e4ea973a86230494469430d824a2012185c34129550c2632c86fa853f005c14f410b8bae17bc513850522e21a3c297920b0016042a179c01307820302172c40d00690b7e975850520590afe43182be85af004ca7880c085a700b40af42d1902a38da166c313063e425a118c44b0461092e1258b4685971c14a7942bd8dda1732044c08900690aee35282bc84cf2afc01a4005a3fe0014213842902be175c0398612838b1e7c5a392ad038a099a0e3c55f0ac612220e2d2ad0ef21dec86440738d2601ec6d9405da1260174769400580a247fc2148005038e1a4c15d81c5174601cc16682cb1f650b368ff8429000a071c34982bb038a3b4c84a81311fc50b2e56783cb2bc20332039d1ff084e00140e3869305760714039424b84961d345c042c5858a50d2163c5c7265e157c18840ab8156116401a42c389ae00d215fc44d04610ae60019217090627b2159c3df00690abe066818113750ab62e8803485031ca410542798e5213b4a1883530f4a1b3c36086b1065509de1c6920904ee0f0c16d971484e700645a1425f871a050cbc3424dadea3792046c08d006901de22b8077006908de2449264840b114c102803481df03bc01a41fd92ce368a0fcc54f0b5615320f6c5eb0ffa15fca72419b827205bc0b0904d048258dc0c6901e82f304a46fa924882eb17bc2828a412af62b520b5cced302d056e2829894829f1ca416141158e0a137c3c0410d8b3214ca079c5bb2b7902de767853f1d5902064418773010200740a580f311061dcc040801d28fe233c2ed80b7064e1b343f08ac71f562254965810d03ee0b1c2cc8ac928961e5c28385090d22053c2999435022a01040f8414fa57e6102086c8830ee6020400e85db0a6d03ce07988830ee6020400e87e10b325ac43c9886e81e7220c3b98081003a176c46f88830ee602042cc801c8103020407940df81be) (ReplayFast.packedGroup 6 0x17e42e6417d8e0e1f3a0b3c5d7012e326c2c5905c82bf1a0436d86d728b2063c0be410f873e0f0c62a405f8362441a014c029021e059c87340298052057c308805f0d9218849cd86c70f4e196485190ad0692430202fc02902be1844364805f23fe19640c5c1a50335017e08786c90cb2017c86b83fb1ddd017e3618621021e1b1c3648e7f02a2355a014c6590d861b24014805f09f2062c8ff81a50341062e768907707f6062a02fc6c30d9213e401486590c42075c9cd805f03171844843405fa0ee0d2483e40298c421b2401482db0d8e043c32c805f1dde1e9c84d405fa1ae0d3c86f40298d8e1b243618029021e06d402f80891ddd054630890ec80bf493432a86570cb6196431f87a72052062c1368f8f2196428c86789cf219a00f402f81508053067c36186c9005219640d181a588360d941fd90fe834713e40d0c61103372c5c4ef8195869e447a014c6c30d92188c310939b2c4e1b2408786c70f4e196c32a863f036a0904814883b2eba4cf4014819511f645fca1c9090832b426493941918cfa101a0c0c18122023bcc1b290f8830306041fd834f2229060677e83491e09043e32c81e703d61b24087841502ce42bc363909f0cae42dc0c092dd1fca18fc361865503aa42cc31092d305b6501485c8191075e4932087c1e7032a07ac364810f2181065630886c32f01064683089bd07fe42d20c6d32f28f5060676c834f214905f63068103268505c662a83c3168d059e36181670cb21b243108b4702e205f49cd80891df505f60b886590d92428c0f480a282e31b2419e83990cb21b0c0b386570c4205c413d89e907d905c60b881e703d23b920b8ced703d642420b7c3991e3d059e36483b082cb17c412a839d12922314426884f0fea1eec18588ae829b1bec28c80538c42014c00a920a804b00948b04147876e0b7a09cc229065d03260648eef21ce0d7c19590df264643c207fc13901fe0e641ca8eea8273434c77383df21c103fe771832b21a9032677790d70732439a053c6210d8a11f2052cfd71d6606dc7ef40a381460cf41af8efa81473c0c1cc90fe81274eaca3d88b281030204885833b221d02061ef83fb2279017613085cc80a7188c1ea8464808706cc0918705037d00b6214852305560fca012c35b0245008e89f832b2261007612a836d1099003e044813a800f05340af802d0482001c1c08023001e028c13d801d2b86220c0e7816700a602941d5834501921b34040802500ba010c048808881031b3412080070246003c0ca816f2b8605f414a81ef010202443d287a30e7e4a9c0c883b3014e55dc33b40818482001c36681ef03460e041d5834513865d0c1e0827701264cf484c808121c2434c1a590d881031b3404087890926121407f87210e2a09bc0a383110f5e219a02ed2bf004a3b8c7758043012209dc1a58ee4808706b402e4025ae86010c0e4802526fa02443d240c98246080c0b740a5824605bc1928afd0271014e12080070702003c1b382011bae2b9c3ed851d00a6020420f82f704ee0c1c102402d801e00b400e80a38ee60b4a016c2d30192008c0b7800f032a058401681650bf20b8c92594310e7e1d6c06c87f5014a064405185e9126e231c6c5826704f205c2052c5f924961d6ca1889f110fa0d9c0b083830ee22b4484688252ac630e412380a506aa39e401f883b08d905960078195004605bc0b0838301920a540be81cf02ce375c09c818d010e059415182271d8a4e1c7c14165823a4a9c0e8873f06fa0244b27402d82c20324007802302de048c0fd802d02fa073c0b39503001e06540b7812310e60e0c0648379052a247c490982d126a37dc2548325054604e40cd82272e5d00b60b0836110e6003c0ca8379052a17e492594310e7e1d6ca7b849701b21fd496081710782248418b893522de028c0c8400f84320594007985705a648e40c0400f834a057c016823302ca04e410c815f004605bc043800f032249240d08281270e3b820d0c1a10245003e011816f001e059c3e2820702fa0d840b281390416074c0f680c913ee0cdc1408917125645ac15881230422083c44442338432057c011816f06c2081c0be816502e208cc007818084670a5c13d420b8f8a1522103c1652c0e0864103815f030200b2103c20702ca057c0918139010e08646518ae32c6205ba103d60702ce0864103827b24be0b8c6518f33087a09e41568190840f28ec0d281650272581c0b3815f04321dcc35282cd02de0d843e2925f032215fc49789f713fa45ac4ee8889040e1bc410580c884330584169416582be0c6401681612135003e0af816119b20d0c1bf8d7d02de293c091831b2c0e05f4007816504072c0c09c400f82be048c1bf80c901b23e240078143288907c6104817306ca0da489f41b19e1a0d3c88d40cf84020dacb2680ce835f120c28c41739e06446c89186110676447a071c437086a3b1a070cfe90a7a42b2049c3250d9a4afc4e181ef008a4f92040c09109e5014e0b08053012602040d2405382be058404880530d961e8c3d281af01c20d9cb828139010e05c42638ed91bfe06c447684a3205103860b080e080a7014c0b9409189e213b404881f102c2038c0c0c053012605ce064966d035e057c0b3816f027205c41b087c5010e5854a4a88e68127014c0af8773003a069409c81710192021cb0a88e523c2))) (q (ReplayFast.packedGroup 6 0x1b6c577905b0f421484291851102720d1c13b8488829b441c87f8353222103de1a5911a81bb08e465c8122806b05c401a8f1f224a0d948a24085835e0c2201ac0351e3e03741fd808481bb05bc89b408582e2451201cc471081900d60a6803501ba00e48ff9113048a42240a98059055606d40428dab0e4a430c00f8d190c320c447e78f6107da50f44e893ab28f619ac8048f9b0826455c17080f701420672155c2ab24f64024291812d1f9d0aae8ff908904f244f41c39133090604648ab82ab287a0b5c29f9008855719f416d85cd0abe402417082c1121a267409688111f9e14ac8a74245a226053401a80dd280a02c4241826e831f0af416d82d108c2548c0c783a6829b00d406e9113025f0bac16d814d05560034005920b05f61884293825681bb39b47198659149901fe8c0955c807300d477c8f150cb21a1401c95a507b500e613c8d87280a0b6c16980b109060a2a01ac0351df2361c03f8f1106463c2401c8f1d0a563a9c1228279090604648ab80dd05b617342af812f1d69091633183db001a002c17582fb076d00e603f8f1106463c246c3803922ae06362b081190d1e51ec0a6920b00160aaa08cc2790906063201cc07f1e220c8c7848d870d2e1ea401c8279090647fc76680dd0a720b6c15c85cd1b56157c0408eb481bb0b5ca1e853f1d6900e603f8f11108e361c34b92171d7e47fc6d580391d4e0bac16d814c80ff0b4c03f40819082046203fc1711e12274474f93ab095e3c6a01ac035065605c489b403581020cec044807f006a0cac89780dd05b639848ff9085048a05341558fcb001a002c09682fb0506486c802424585b614e419d832b225e3984046808904f2120c14b85cd265e2d1c2af915704aa40140c8812d0f523f2c295914281bb46cc8428673287a0bac4e893ab200a12447cb91411eba091405080dc81030cac34b808102e24412016c06f008a00b2224cfbd013a07a40f28fc08887052c00943c186460e1c78b4351a2460cac7814243848644c4789835f223d090e121838706ca446a121cf0306a23c3208cc7a90321037606e8119048503760a988b911c20372107c20f078110ee3408228841f10ec1b2820e88773b5c1b18edc83ab05c40eb41d383a6075489f83df2219108e7fd833d2005107e1bb8d4e847b01f4bf7832b0479106e19780fe805b34240164419a6d21cda1e0d0bd1db60da48534053854a08e4091400985d6016c28282db055e173402983db0df6002c00443ad87820eb45a043fd85b60abc82e420387fa080a20ac2a30515074613c84a10b860a2a0c0c18103a2060420a8ef5067a3bfa20ac18106be0e6487d4413a1123e6c122914c87671b6c3b783b31fdd067645c8909033910360738b4087ff3f0c0978ff287fb0ffc19183fc87ff0ffc1a882e521f90ffe1ff910288130f24891434986960d2489f440786c644421ffc349222d0ff61018363079243e21f9c199130a4b8a004c2af001200346ed43ef87620f045a343c387862d042698c548787131c2628b4682b70b6c0ad43a385b608a405183a2877b14141cf415b855e056a1dbc2db0a4d0ece32b818f10d10ebe23b8c548407080c88090fb06a64422101c203222a0d2c8964203867a0e5488e40078406001a0d3c1a7000d03b6076800682cb0594003402d805a001a0afc15f000d059e0b380068317062c00341a18342001a1d5c3ef000d0e862048006813302640034287850e001a086c10d000d0026004800683e307c4003439fa7b2001a0b9c173000d0e1658b800680e701cc003410b8216001a1c0c531000d05d60ba800686ff37cc003414f829e001a179c2f3000d03ce0798006849f093c00342ab8556001a1bcccb3000d095e12b800686e3327400341f783ee001a080c101000d05de0bb800683eb07d400341dd83ba001a0bfc17f000d0db61b8800680c7018c00341038206001a1b3caa1000d0d864ef800686ab2ea4003434f944e001a1a2cc87000d0cdea178006863f5424003431b9582001a18cc965000d0c5e4f48006862345c4003430ba5ea001a183d5cf000d0bde964800685df4b2c00342e3a3ce001a16dc5ef000d0b4e2c58006859b166400342c38b2e001a15ec593000d0ac62c88006855f175c00342ad8be2001a151c5f3000d052e0a58006852f13bc003429589d6001a145c613000d0a0e30780068503182c003427b8bb6001a13cc5d9000d075e0eb800684ef1824003426f9482001a136c0070bb21a0498886070ed5099e57682611d523ada130c13302623e9212fc06f1e6d05c63088006821f043c0b88b4081df11540774247a41a0fcc0774241800e01dc25f81f08467144c003415182a2001a088c7e9022108a636d80290da5089e35b83bc843302ac82d9014842342ec770832b06be431ca0290ac841f0cec854420bad225a7a103c089073e03d2101c36f2956477c39687ad1c6d05c6161817083f70cec1918ed883df3b748588387217907b68a4912906c645420ebc1d303aa277c1ef913e83ab0cec1fd911083a7106478941d1870e0d441728ef081471b6c01491c080bf028c02f41cf8ef219b40cc898707f907267ff853f225506fe89f9405223d06ce34b80aa836311cc01486da835b0e4418f416780d6059a0d2d0f121ae0d2c86f4195834a44340ca8f1280bb017415e41a3af4e1d248db419b90fa) (q (ReplayFast.packedGroup 6 0x39e038848300a2000c058814b13a206d404891ff051e0e3407f407180a206d413c807101ce199c82a80c92d460a2a073c1b5060a032e8ff88ac80e307bc0da830523fe564411a93311d7a0c8c1c38d8500e209bc4e8947b01ce08ec5a14071838e50f2028c1b5060a014424780c9036d01460da830523fe01c406581c501163b6480a91ff036a0c14c29827900a2328468c80c906220c1ca3d943d04760b5a065c319036a0c148ff985328160d2402881851942346406480cb07020c442e089d1287a05221a4c1b5060a47fc80a4319a3fe06d41828667202901c61ea93950016005c9d582db23fe06d41828071030627b2187c65f138908660da821886134c8c16f932483df06d406441b7836e07ba183c1b721790c16037939c85f74cfc05542f3a052536c76942eb83d60cba007c3a5001d0b7e1668306830311440c042d9855e0324145419b855e1a24454809105e620e4b23816d0f661eb40cd852d05b2109c9c6900d224a14f48a2419b8f660abcb1e924303350b6603283670e6d07ee3998e2b0e6d023e33980592e02271c04741b783f63b6c19590ae814b3af4052853f1e2e422c0db9056859f1c3c60440e181c243020e4c1c9223d0a5e051843b2c3d09c63428228829b053442b42578546095a135c353227d095e048824f855e0a2a10fc09104dd075604882d883430a8c1bf419f9c720ff40b0c37d0885042e27a809183aa068414b8091033e5564068814b02e20584044808d00b6087c127810b0621093e34b8013037f0acc0df410b85460b7c08586830825087e15183a506fa2d6c5a186b700520b7c12b84130215068614b8091033e5564068817102c2022404682a3061207540d083a506fa2d6c5a186b705be0c5c0bc8f4083430a5c0cf87990f2605c40d08d9700ca0334a9c80528343024414b819f061207540b8816100fa0a8c1eb81a105be0c5c8ff86850cae2aec16482cf061d0756048819f02c2022404686cd1665067e0b8809102c201f40eb8091052e058402d817100fa12fc09781f082c30a5c048819f0f3233ec0b0824f260205c4175821f012207541a68270843f19341fe8045002649c41ed826b043d0bae048829710da21bca2a834d069209c604882ea849f05c4048819f0f320a5c02d840903a5067e17d83850122067c17d81710696052c048837d00260bec0cf817104e2062c15182970122485c9e386590632522c12783050d064f04428830e84e30a5c048955901a2052c1be8013074a0bec0cf817105461b3435b840d019a09c420b93c70632522c209824e881b024420694070315104e0948f40881b0a5c04887930472485c0c542fb833e05c40a582fb069a024414b8feb0122027414b841304721e4c2064413a42e078c17542fb81220a5c0cf817102960beca1d9217069a0baa17dc17102960a5c04884130f120d347f582fa8827052c0b8819f01220a5c7f5834d08261e4c029441381221e74206d56505d50d36048837d07fa004a0cfc091033e07561fe93b0833f024414b819f1af204ba0cfc28302e20a8c14b809103aa067c90993ff27de50143428015029249241a682df265e1194319883510b23b4a0eac09103a91026097820887fb0b4c1fe40098156002403b4407884a004a1ebc17103ae0ecea028194833b14141d1819c82bf0b340da809d07660f5c0af84d5032a4d5c1d4918323fe4fbc10095fc87af06d404e83d707670b340da81d7059a217c1d983eba7fe06521ebc2cd03a64c0426a43c1855a0d120cbc197132e0f8a1dbc2cd01220db6157841486a30d7463a42eb85d6447a1a5c4bf03e10d2602294a086830bac88f840921fd0bae1a482ea84a3094459e423b870e0f04191853f1d65039e11a80e704750bee152812285d7101c88640e781ce03a420e42e1a25644ec1af8f24834f1fd40d342d985460dc2168c2cd06d90b0633786ad250a0b0215ec17122690aae151814885373bec195911084ef400c1ca900a848b05c488d422fa1ce43c41a990de842f1a04985421188463ffa0cec2d301560a5416981d28307118423183a707d6009a0a3c2d305b6051a0a6c7490e9a302a09cc2db05620a2a089ce51061503fe1488db5051d03de07b814d067a0e5489140f7a20e03dc89a40c9829603fc16982c3280a0b0c0b880c9013a017a07fc17101920b0c04e80ff058605c4166809d0192106c102832d071204e206fc511055e173424d93b88193052c0b882c3013a0b3406f832f0191037e161809d059a037c19680c881bf044c1eb80df05a6148c29082c3013a0a6c0ce82d9042e05bc8d9818329d208420c1c22f0ec2060c5eb422fa0b6000caf64217a0b6000c10b814e833b0b0c04e8341027205be0ce835102de0d7c78c419da26a446c1b48f0c82730b4c16191b325a650f4729411381be0b4c2918521058602741669217033a0cbc196822f019a04e413b8e93048a044a13bc139013a2ccc122c8ad1e323c348d9816f86a60d4209cc08d01122cca06fc5230a420b0c04e82cd0db6196436c95ad0c561a0434380df242e0324197832d027226b4b109859045e1d0c39d87a130920a2206fc2cd0586196436c86812b5a1a1c291852107ae05bc02d819d0e4e0cb410b81392c426164117874301be0a2210bd05b042e006a0cec2c3059a0274064416f859a0b0c04e80c905860b3432c86d90d02) (ReplayFast.packedGroup 6 0x1ec0748f6d25ce099c161839880f73adc0188399077e12fc5a0846f201a01ec15883c30ee6023c80582050c8a4d9c7f0867303760164205408f886a1e1c7ff84ab201d01ee5a0846f201a3adc1cc83bf097e02ac0c083b9055e04e414582ad26d601ce10b8f6d095e403a026c0eb08e22d02023c4bf008e00b47fd827725ae3fca023c4bf1ffe08441a993c9201500ae0dd8fe080433adc07b842f1d6e401c0998fa51d6e05c4803833b0042404c34784271ff60a540238f2f0056375471c82810506030c02680731fc219cc25390110f5a01ec28d85cc80f703145cf80ad201a3db423b80e5168101ce010901300f619047f44047808e038c7f08073085e47fa039c04701c63f849b38eb7200e0cec14a84270042404c2ae80cb050614b2023c1050d2e02ac75b90030656011c02680731fc20f2c8038eb706564b9c2958e391eda404407488470c86023c0178fd9020f34747f4407380e6093a082ceb720060b0c19540e39d6e038c07bc33b01cf05c480340e39d6e06ec3398295085e109c8038ffb0062129c80880cb9c720b240b540218862402c2138ffb0c8a10cc75b8031085e401c337884504ce00847978047009a5c0405dc9c123ba0f8a026c1bd03763f647f98fe11fd201ec1114021885e10cc21384312016401c42282671d6e008405d81bd03763f647f98fe11fd2013411140bb885e10c480582810866109c7fd87f501763f84975936681773adc01886450cde401c4229701138247741e289bf22fe23f4253901104ce0164047937301760b7471c81f31fd2567c164832703b23f62010d00b1ff61914018802100f63db47f080e50376023a061c0c30862402c2138ffb08663adc0188295200e09846ea800d0016011c0268f2f1fb206f406280c90b9a404c33784a70a364042064d32f23e10316048924320a6403c8068775075d030e80380c30c9a3fec1e483f12015030e6ea90071d6e0fec19d8ffb2016021413340c18a8a14ec80340a581ee022e0b8834080ff03044d6829e80930acc221402780260a84060401b80fe4c12001c1ef0342009c0a581ef0036000c024808d036a051c20340719e163c1429d8efc809307bc013814b0036000c0da807701de123c2488483009201c4045842100260b6c05882b9068e579a038c02703de2d1c1fc814b00b6000c00d807701de120c0468f0f016201461be8012809306d4148820e804f07bc00d8003004e0244121402783de068200bc295002d007e0438b46803706d40f781a10139005e13c8138800b0a5404e4003802e000c21481a0800706d400b80050036007c00182e30b86172c024837f0d2606d4166843701c6009c196832f25124052024c017000a0bdc0da801b003e000c728804900e210dc071802700a101c617185c306fd012614a827902724d9a00fc68508560b8c17b84611c7a036a00dc005002e0a5400d842b086a074200dc0170796005c002800305ee61fc45682e30b8610dc1bf4005836a104400b8049003e006c0028295036a01c414481ef01560f3424e861d0f3501c60da80c90092006c0028017052a06d405583cd093a1e7c30e93eb0431012600b8003000a006c00f8049036a0a4403882b126ce4052038c017052a006c0018005003e0124055848b079a20240da829105e609e4028807326ce1a4c9f5815928420932028c1b505224052024c1b5052a10b421b803f0509007e0da8411002e006c001801f05624d9c76380278752405200fc003002e0dfc03983128037001400b829504f20fc42158435027237ea002c017052a001400d8685086a044a00dc1b50822001400b8295036a03240554005836a0c140018017085609e414a80c5018610a41e6848b000a4d9c456400585b624641f38125169d000e00b8279036a000c02483cf20b601c424580c3000a0b6c1f38b4e800b06d4024905b00e2087430c848b002e039c052801f19a60ad468c83cf079a10a418280050006009c028936b019606d400d83b706aa5bbc3b640cb829e0b541908cb502fe1db2013c0c304f20fa401380cb02ad006e00d832c80e306d4024801701ce10a41828005052a01c40da95910ec1032e082804b85461732024c1b5002e039c052804b036a18841f480492b1a2c5418d4049962a0a5417b97611e96012417d8463030e06141668027056a379c08382f507060cb2025c017036a0a5407380a501960e9c33082f700960ac48f798ad036a0a5433082f700960b340bd814b065d012e02582fa819709e406540e7852a09e4342842b0cb60e9c065c4610c0e56346b840b786ba30ba052c017014a10dc1589367206902960da8957052a06d40558005079a0f3cc29905529d201c6b51837e80a30e9c5528184802f06d40389017002e014406481d280e3005c8ff81b5013a22b200bc05123fe06d4a0283f10d0a0b6c038865b002e0244114973b0122057a038c6d905be1b5a00bc051120a002c00b9405036a01c4ac497610306195c18b407187e247fcb9d4051836a0144a0282db061101460da830500a201c4345830f014a032c33390550aa10296590848301624eaa038c051036a0c148ff827900e2123c07381711d7a06dca3d943d05ae029419d80b70372149476041b7a3fe06d41828ec70922123c241809104f20b6c9ab82130752579c1a183470b9a0b1c76381b5064e06d41b5814b2bcd)))) (q (q (ReplayFast.packedGroup 6 0x27400d90e703ca42ea00dc0010016027400d839521ae0794851401b8016027487881e5218d0006011800b0c9a027400081e503d642b4863835321750006011826f005a002c022809700da4e24326802b00464d4400280010066148401390e7023a006c7e383530891006e86f90f7003641ba019c16121d900b60058045012e1934011802d07fa4f1c29190df00fe0df413580bc805b09e40118523082900ae0058e23001602740f1864d045e008e0b8800b2aca0114002809d0c9a025c0da801500da0a0c01183fd278e485c1ed82d706fa04743319145223e421c828930503da242447e81692aba3d7c9948fcc8047002c32681711bda0a0c140800b008a025c0368055013a06d49c4864d02e2559400282d70046124402d837d023a046c88f90871ebe4c140a980a1121222e40d780331f99008e7cc853d1f25002e00581710056008c34b816f04de0fb2011c02b0d2e002c002802d07be0cac0119106805b1a5c0b7868f0d261a2c7868f211da23c941ca87791df614847918643108207bc160402b805600d40168f02806b00ac0238f188057002c0159135006a148cbf7402d84de0122015c02b005a00d6023805e805b0d7c002800b0a460b3428b812d1f8e4c8c0f38fac80570e6414d800b0047148c11e400b8016008612180470042008c89a83871e31008e19d83231e190086121804700463c4a005c00b03a6016c00282670a56013c010837d0262009c10482db031a4baa010c1d30122016c7899149227e0da40468089223e2d1cacc80350eea451c68d84f52756421c08c85390102452a005c09100160f740ca82671c7214ac6f6802706fa03048a588590145002e002802d00560084005921280430084016d11f280a14e40488271107e3c4c0028e39011a216442f914b22921ea48ff8191210d00860488021032a09c41d982db1c7221649754021800a0084015c1311e0500869e3848300b602c4a0240059baa00ac801809100420a54016900b000a3ffc3428271280a0b6c0c789ec800b00ac8018021052a001475b836501cd0016016900b0056400c010806f000900b6015900301ce00ac8018021052a0f241b1833b1ff63ffc3268eb6804300ac801802d2016013401d900700423adc21f84331ff63ffc322867100e63f6401e80372022211c2538197037214ec7f98fe112be404a01bc02b200601340108eb7087e3fec0398fd9007a00b480584331ffe19c4322803b200e00dc7d283c723ba3fcc4e0806724ce065c0dc85390a763f84294901280cf008475b802d201600ec803802b2006013421f8ffb1fe60f1c4a9927508663ffc338857f108a020c809806712be3f8201bc0731fb20134015900300423adc2198fff087e3fec01d9007005a402c020807b012a00dc7f081b900ea15fc6f6807e80f7008475b8ff303ca3fa203ac03d0ce2191405d926680e7008475b80732022027c7f9407380423adc026802b200610fc3dd8063007600ac80180211d6e013421f87bb055e14b41628ff2804300ec03e8267005a402c015900300fa00847ff803b01de401c048852b202201cc7ec802f037a272c71c89c1137e23f48bf89b7041a3fa40f98291039a0a346618fe080e700ec016900b0056400c03e802101de041c7f9404d8056400c073802d20160f241b1833b1ff63ffc2078eb6805b00ac8018091005a112c27a403b805605c4801402d8056400c0488dd509ea10c42238fe91c72079c0f98291051e00b410088590e4e0dac25a402d9ffe404c2b680c1002500ae25f802b05860db2015c03b00563fec026900b06560d4c1918eb71ffe00b4803404d807600ac7fd8dd5279204bc75b835f1ffd00ee0158ffb007200ec0268fff06be3adc355806f83d63fca026c03b007212fc023c26f280900ee01c802b1ff6402c19583531d6e4ef47ff403985860682015c03900560efc25f839904220fc475b4039805600ec21a8fff0956403c01c83bf097e12b47b68fe90f1e0974136403b807600e400b802b077e12fc1bf818106160ab45938072807700e4015844d034100e61e1804d005600ec01c8069089a12fc07983bf0d9e4d141cf403b809a0b94023900680733db421c84ad1ffd00ae805803b1fd201bc7b680391e5e00ac3bd900d045a0332037d00b0076013403a8fe903563f84339806f078604fc3b98f2f1a02267c0dc8fd880eb00ec026900b1ffe19c41e18773005612ac2568f2f201e3db44cf8fe9036a09749c3403f8156097c227403b807e00ec015403f897e09dc1df8d710b860b0c1bf403ba0163fa43bc900f0ef6403425f8277045a033400b98ad1e6e40e47ff84ad1ed900ae25f8277005600fc01d8b41168e11bc806813f1eda12b42578fff201e10dc3c5807a807700ac01f900b0c8a12fc13b846707e606647ec898323ba0f1401d8fa5002e119c80580751eda12b47ff806f04be4cfc80781b5039d01d62e48b4703b6053c0b1403f897e09dc8058eb7009a00c4233926b130a0662015c4bf04ee402c1df803f08ce005c0478eb7040a00c40748f6d00ea403c336857126ce00aa047c4bf04ee00fc0d084bf04ee10dc7ff84ab095a403c7b6806920723fa201fc4bf04ee013401f84371ffe12b4047403f809a00fc25f8277077e113c0378fe927163fca047c13f1ed901ee1df844f00de2d1c3d1826f1e6d013675b804d1e5e) (q (ReplayFast.packedGroup 6 0x2b401182d30a0a020c058806104f621c443d85cd06de18ac1f2892d0ace0a8c43d8145135a4aa2030c2a30a0a0b4c03097570ad102c605280a306de18b431988ba810700cc41f8b4704aa0e9404140ad85460dbc28282d304f6117c056862d05f229aa052c12300662d1c1b995cd128a45a41c980650026028c08097a71699028e0198023168e2d040fe8b4a80ff00cc0118b41168e1c1409186f1011a00cc0118b41168e1c045a5406580fe00cc1b98b47014602944018023023a2a042bf8b4128be0ba419981550532064c5048945129207fc4628b0100ca2132052c03300462d1c6cc8b40814700cc011811d10060dcc5a38b4115023664019811d100615fc1b98b4701460e5c4a289491262262c462945f05d207e458094a5109a0a64a1c869b0d3d028e1b9833328be01fe49a894922b1019634d86d480932d4c1da8b728083062402f4023804650c403240238066010403280490046028cb03807e80930104a3d83f50091008e0208023006b00d4120409b81360a8c1c583cb052a2a9445985bd043620b458c8e510cae03b204dc03307960d5414a95b510fa09e421e8233089e09b48c7804705d602c432b82fe80cb01945a6409583ce4302048c2b306fa447a03fc01b00b6008c016406580ca00cc03f8b470e9201be4f08b4a80cb00cc5a3807f243a56d4091405f854601ba020c2a306fe008e04882d30586019404a852100820e2401d80a5006605c402f82bf0046439a020c2cd0081025603f809100ca0b4c5a182cd072606a4131406580660a8c16182d310f60b3421e8297014a14840e18064812300cc03f82cd012a2d2c1ae82d316862d1cb898b4d0722024204ac2cd1691024e08b8000812300cc151887d058609540d8809305660fbc052848d222d020e1d1913e80ff052c59e406b8036016c016c2a304f20a2c000816715d606bc0164049802e000201ec2a3158900ce1518345006600f405d804904ae000485692dd080a0252034c06900d60aaa01ec2a3007a0abc03f8091051607541698041906e09cc020403d85460abc02d803303aa00f404894310106089c000826f05160fd40b380491072326c0b7805f21be141c06f823703c2037203fc033012200040a188ef013639f2019c25700fe032c01980a48197087c02480910f1e5014000911b224e050c2578f92806700cc048816e81930b3412340c5859a206a061c2af15190306169815a814f0b0c05340bf871e033a05ec2cd094900860ea802081770b4c0bc40b1807a40ba056c2d3077500de0a5803681570abc2fa40a1807a036a04fc091046102661618120812f0244968409581221e8a047c03d17ad023613d8af8811700f4148408585a60ef2041c2a30782497c01e80990d860e2c04980a507aa0f64bae8049075a05ca040c2cd10c901fe93d800080f7574c5e14077854631042f68749067e2db45fd80d3071a052408b807b00ee0ce41bd8c212492004c4d18a191436245c47a8d6f04fe048c13e8bcc80ef0a8c62087490bda2db403a8c3f067e2fec1c680d30292045ca4b82bb143628745e6893513ba04540918d77040209d413e829300ed01ee1518c41067e2fec1c687490bda2db40698149022e0cc419994970576286c50e8bcd126a277408a8123040209d413e807784d2308412982ec80eb1d2426f8701236a0cc45024057987a25ec46391e112e245ac50e89d900ee015c6208749292e01d419894e7187d01de5fd80730e9a01d461f4057871e01dc0918367187e015c1fb980101662f341da8c0e80ef045439f831e80eb09ec8f089d909be045409191e515f101ce6d38bfa80e30c4418b82d307a6109c39e8dec80df0dfc000406d8ffa15fc8a54067812210c41384055800a072429e80c122950146068943110fa0a8c157849904ce39c414f8519019203ba027c20b0269013603297c304560794b5440478a5a018c2849254808b079405f404182e244ec0008c9b24e23c94170832b25ba454a01ec09105460b6201dd43d13a20aaa014c2211699009e13d87d500ca5f0c98d82ee80430a8c32f81fb11021b9428c401b859a009c010802900ee080c022809700d6006a01bcad100a100a61668027004200a401ac34100672a540004029897e008401382cd03e10086010943d000100861fe8027059a008400482db04f20a2c02d800103ae157ca0a400989ea0022013c85f0052009c1be8697059a06fa010c2cd01220082014c2cd268e00840488147006600a435d8125268e217c18b82cd05b60084042831080670b3442c934703c20c7436683250026501401486bb024a079c151943106fa00d4044837109ea00cc13c84910906123c2e68239054a13f45b7811f16c500d601a83c309ea01c201ac279070a0a2a019c00127fe062a016c1d707d60002015c50505a602241d2825507fa0e8c787400b84f600ac00b82b1001621ec16d820d169a31cc0668c5b05961414aa884188057002c1ad8001022e2d346398089025230c4b3c894b129223a447a8207026a09640848174801702441438379000215cc08b8b4d0112360c09d40018056006c000800b005a4c040198171049100ce0208c7b011500b6015801b0002002c016804118f60692016c01b02e20ffc876402b803605c4005809d03d6067c876401b8016027400d81eb0002439c1f88023a1be0cf486b401b8016) (ReplayFast.packedGroup 6 0x1eec061403d983a331c63c403b9c5600ec0fb814b00260334077810b01fa09ec16687e12d6203140138021053e011c8f780c90da2022c0708143019d009eb5887e101de0b346a3810d07022bac13383d3004e55b4283808105fa20f201dc0ef097e052c06f80db000100deb038ad1059a0d5402f8089155600dc78940018002004ca1e82b3048a0242018c01300760242014c0490052315c1ce8945128e252c8b4916b13ba5e9c6d18c7718ea0e441b380d102461cfc0734029809a31d401480d3012a301c01e8049008a052c1ce894522d25e9c63b81ad02060c0418f90e70ece00c2026c02901a60254603803d071a0124022814b06ba458463b80730e06048c100807717b20894037839d01d2426c4a589490166096c4ee88f501ea013439f81090f060c6c1fc40778b7e02fc13a984c80e70124022807300fa022414a8049073a252c4ee82c3079606cc3c2407380920d748b08c770052034c04a8c07007a045c022814b073a251c4a5894922d623a447a927900fe013409d87bb016604242b983110636004c21e809080530124022802918ea0d448b08c7700e6048cb0289da80e701240148c75008a01dc04d8c0701061bc4039409b84ea2f6403780b480ef0124014835122c231dc1c88c75008a052c03b86f10e3a1cbc0418c0704025a1c18680b52136022419482c324be026a041c04506ea1d344ac407780920114039c0d7016a02cc04483cb05ed00a60248045029600a40a583912b6a0cdc0418689006242ec0638f94800f01dc003405780ae001a027c073000d01360278006806700cc02640ff80664e42004c033001100ae0038033005503e6019819c801f003c003401f8066007a060c033018103de01983a281eb00cc07f40f380660fba078c033078503be15182d081d70a8c1d040e98802001a073c115000d0176151805c81cb0b2c00340898112001a071c23f000d010e019804281bf0a8c0bb40dd806607d206dc2a303b90366019814c81af23ac00340d585463292067d72b000d032e19f8006818f00cc2d940c580661a8205cc033060502d6b4f8006816359bc00340ad9426001a052d695000d028e019958681430a8caa3409f81aa001a04bc0d7000d025606c8006810f02e4003408580662a3a041c2a3116101fe07a800680f700cc39b407580661ce2037c087000d01b60198c2a80cf00cc60c4065806630ea02cc033180901560198c7080a700cc6394049806631ba022c4d3000d0106019876c806b00cc62a4031806605c414a8229008200d2017c075000d00a661e984b18ed008e0198c731b3231e2003c14b167a00a4003805303ee2d0c0118b4d2c0e50c47058b3a805300cc151800700a6008c0fb8b43114e0d5c16884bf168e0ddc2f598c303be252c3fa89dd0189008e029800701fa2ce2003c00716910066af58da2800f0a8c019802900462d1c41f800705860b4c12a8b43083e00640188bc317320e2c0d8802e806300cc00382c3168e008c5a087011b4645b4201402f8066043c15e40198066001c1698b43168e0b0c12a857300462d041ce81651296252402489dd118a048c201884f06de1bc4bf94007806600a45a3883f0726001c5a1857f003200c4876913f1cd6011412a86990d4a3c4c02989ad065e07340ec908720a20164017937280a700cc0118b4716820e744a3916b1b462d2a017c02f121d01261ad9713169900c60038b430afe430200cc019000e2d0c2bf883f0062028404a80072e362d0a018c007168600642bf8033054620fc1148697055e008c5a08b470516399c734914500ce025c22587010e0a1bfc37a838506c2447c091847508d600c404683e3148a254c2f483e1116e13fc3fc88d70c7500661518007168615fc41f83930c5a188431580190d0a1a041b680492e36014c196832f0436584c8a280a3228d014e04f80b503ce07840ca89e300a501260038b430afe43b401980230d423da400c80f90d0e1a043428683000e2d0c2bf883f072626b4b0f914b00aa0ca439380a50ffa050c4e78b80803300cc0118007168615fc5a38b4100323da402491450e0201ea024c033004600647b4862b0c42001c5a180f10066008c2bf8029107e0e4c5a08b4717321c04700829d21d244f405983290d4a01245ac40198c5618840038b430afe20fc1c98019135a03c471d4019806621ec0038b430afe20fc1c9801900ca1fd44b180330c5618840118b4721da44fc0a0824b0eea029439b914480cb001c5a1806d169900660038b430afe20fc00c81ca800f0a8c0118505000e01bc2b3883100c901be01983e50d0a0ff40044007800e01bc0198029168e008c5cc8137141e25cc5a085d50e02030441f83930b6e0efc042831702ba43ca037c2a30066008c00380c10a0a0abc92f808300de17344408e7b0ed2028c740406f8066008c41f839316822d1c2e5807f00de092c05180a50246542c3738bc2814b5e6465d40a38066008c1e18b41168e1c043ba81a3178501be0198023168e2d048aa870100de2f0a03fc03300fd020e151803300462d045a38e2721e617343808bc30e9243d403fc6e90ed1001e157806524be04a401982a300462d1c5a08007024654340054065806600a40638b46805320fc1c982dd00ca004c03f80a3014a02b40588083106a1cb4014915681070a8c41f82dd0726019400980a3014a))) (q (q (ReplayFast.packedGroup 5 0x10406c9146804705448734015819a0052010d0c102e242ea007c093001d005e0558505055e0ac40689431002e0284738800524860eacbe98498800b0b0c28280c1015621f41c8836b055e017406894310152028438883aa80030e9404480010022016c15783fd05a61414025800501f2120c0798f04800b004416985050009007e00183b104aa0af489f401b870a3c3200cc36f024500567af81711eb5004641f800280131f643f5827b10f6141402586e521c6414c03d80d52492003400a8061284605144004003829600440018c3c800b03dc00440038022000c0a5806515a2310416681f71d7230fc0178c35002e01aa001c2cd0022052c0098019008a000400d8005006e0a541e58c41014e1d2400182dd023a620460787e90132044407685070ad640040a2801f0255000e1e58295059a30843f78003179a1b4418e803f21c9001661f8013186a013c01780a5071a3104091887d01a2581c06e82651b5e02f461083d1023a018c00293390881006e166814b01fa38ac3f096b101be033412880c5004e3d24010829f0066022c36880c8803300440a58064800303cc00040118052004400c80eb0076015401b80532dce01641c682cd00b6006c01180bb0059008e0a58030803f052c034812700f208cc0488012803301140148011059a052c075805f00b6006c000812900590046014803b01e2004406680750032007c62c80e50245007e00c8025003e070406896070e7e0a9c4ae894b13ba010c3c0401f80ea03340218f64803300d402a80ad02450046014803b0296008c009801100320154a1888190fea0e44068835d2c0e21f400f837300d9007e1cd894500da24c408e8e1b05ce019c14980b880330044014943110321fd40a5803b0046581c1c880d110fa004c00f8c59184a0dcc08e8e1b12ba0064609401f8e7e581c43e801f06ba294200fcc2f06e6047470d9159183a00664a2968301710046014803b002200648b08047066a0d641ae844501620b3c60e401998b6006463c401180a600d40a58029007603c4011801306ee032c01e8055010a01641ae85d500221c3c0478067298261dc554946f003e251c3e087c90dee202c05a80e901f6262404f8097010e22f201ec029029600ec01180130bd20854036402395a200f4707802300aa383c01a806d15a2014c2ea835d0bda0aa4b3c8b1d03be359c4a380850cea201c3a7916b02fa2232011c047004630c41b98d9918b5011e8b097a70c6202da01ecad1059a3ae4023804d0079008e6b08d3306e6008a026c35d22c20e744a3916b0093368c62d4047806a01542ea805300ce0d6428285ed03be1fd4036834f163a) (ReplayFast.packedGroup 3 0x3fc01040018002000a003c0030012019400e8007075a02241d2801b003e02740f480208013000c0078007803a0024003800b073a25144a3916922d65e9c0248c788017000c02a805306ba17b415b971303be01b40d380128013000c00e80f10012004c2bf80070586574c010800b024600440128023135a09d4197400b841a096400a400980220b0c00e82af082a26b40388009301a023400c80070022007406689ad01e2002c1ce894522d2009c7a680d72b6e0ca2013c0e32f4e00d200ec039004e007462040278006003e6c1800e803b004400180650056004c3fe813d0039001e61a80110006019402b8006804b)) (q (ReplayFast.packedGroup 2 0x1cf2002c0112862034434482af0586105401c839102a20ca44d6800502da591c0cd80a3061a010a002c9ad00720b0c00280c100864512004c003000e0004161925f002615fc8768003000e497c009857f000250c401c80f1072221f417e82f100120c540108011000200e416180070e4e079402840098022) (ReplayFast.packedGroup 1 0x14b000600041618007072221f415780392862034400480050afe004c08085050156030400b80a11ce2490c02183ab0932003405790f32672)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41939 : (runProg 6 (evenMask 217) (s41939,get4 s41939 0) p41939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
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
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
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
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h39 h64 h72 h76 h78 h79 h80 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s41939 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3007,Z7373,(R u1 Z5 1)⟩,⟨(R u93 Z1070 93),Z3864,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1823,(R (R Z5109 u14 14) u78 78),Z1823,Z1823⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6468 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u12 Z152 12),(R u109 (R u93 Z3151 93) 109),(R (R Z7611 u64 64) u128 128),(R u12 Z152 12)⟩,⟨Z1238,(R (R Z4166 u14 14) u78 78),Z1238,Z1238⟩,⟨Z1950,Z5342,Z1950,Z1950⟩,⟨(R u113 Z2602 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3493,Z7741,(R u65 Z441 65)⟩,⟨Z1402,Z4598,Z1402,Z1402⟩,⟨(R u45 Z2096 45),Z5611,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2748,Z6850,Z2748,Z2748⟩⟩,⟨⟨Z930,Z3688,Z930,Z930⟩,⟨(R u93 Z1581 93),(R Z4825 u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2259,Z6000,Z2259,Z2259⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7094 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3034,(R (R Z7501 u24 24) u28 28),(R u65 Z30 65)⟩,⟨Z1131,Z3886,Z1131,Z1131⟩,⟨Z1840,(R (R Z5127 u14 14) u78 78),Z1840,Z1840⟩,⟨(R u113 Z2506 113),(R Z6524 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3233 u64 64),(R Z7646 u24 24),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R (R Z4183 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,Z5385,Z1972,Z1972⟩,⟨Z2644,Z6744,Z2644,Z2644⟩⟩,⟨⟨(R u79 Z551 79),Z3539,Z7784,(R u79 Z551 79)⟩,⟨Z1452,Z4709,Z1452,Z1452⟩,⟨(R u106 Z2176 106),Z5676,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2772,(R (R Z6880 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z968,Z3739,Z968,Z968⟩,⟨(R u80 Z1638 80),(R Z4862 u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2297 45),Z6072,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2890 u128 128),(R Z7176 u24 24),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3054,Z7534,(R u65 Z63 65)⟩,⟨Z1148,(R Z4038 u72 72),Z1148,Z1148⟩,⟨Z1858,(R (R Z5147 u14 14) u78 78),Z1858,Z1858⟩,⟨(R u49 Z2523 49),Z6573,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3328,(R (R (R Z7672 u24 24) u64 64) u128 128),(R Z272 u14 14)⟩,⟨Z1345,Z4312,Z1345,Z1345⟩,⟨(R u39 Z2031 39),Z5416,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2666,Z6804,Z2666,Z2666⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3594,Z7823,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1484 93),(R (R (R Z4759 u14 14) u72 72) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2203,Z5746,Z2203,Z2203⟩,⟨(R u39 Z2790 39),(R Z6974 u24 24),(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z3794,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R Z1733 u42 42),(R Z4902 u72 72),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u109 Z2318 109),(R Z6192 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2953,(R Z7242 u28 28),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3094,(R Z7570 u24 24),(R u1 Z101 1)⟩,⟨Z1187,(R (R Z4138 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u109 Z1905 109),(R (R Z5180 u14 14) u78 78),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2555 113),Z6636,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3384,(R Z7706 u28 28),(R u79 Z343 79)⟩,⟨Z1380,Z4503,Z1380,Z1380⟩,⟨Z2047,Z5550,Z2047,Z2047⟩,⟨Z2705,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨Z894,Z3644,Z894,Z894⟩,⟨(R u29 Z1507 29),(R Z4799 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2232,Z5816,Z2232,Z2232⟩,⟨Z2820,Z7022,Z2820,Z2820⟩⟩,⟨⟨Z1030,Z3832,Z1030,Z1030⟩,⟨(R u39 Z1782 39),(R (R Z5089 u14 14) u78 78),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u109 Z2363 109),(R Z6408 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u106 Z2984 106),(R (R Z7331 u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3015,Z7383,(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),Z3874,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,(R (R Z5113 u14 14) u78 78),Z1827,Z1827⟩,⟨(R u80 Z2468 80),(R Z6484 u24 24),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u12 Z159 12),(R Z3180 u64 64),Z7618,(R u12 Z159 12)⟩,⟨(R Z1248 u72 72),(R (R Z4170 u14 14) u78 78),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1956,Z5357,Z1956,Z1956⟩,⟨(R u113 Z2612 113),(R Z6719 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z3500,Z7748,Z459⟩,⟨Z1408,Z4612,Z1408,Z1408⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5621,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2753,Z6858,Z2753,Z2753⟩⟩,⟨⟨Z934,Z3697,Z934,Z934⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z4834 u72 72),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R Z2263 u42 42),Z6016,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2869,(R (R Z7107 u24 24) u28 28),Z2869,Z2869⟩⟩⟩,⟨⟨⟨Z35,Z3041,(R (R (R Z7511 u24 24) u64 64) u128 128),Z35⟩,⟨Z1135,(R (R (R Z3979 u14 14) u72 72) u78 78),Z1135,Z1135⟩,⟨Z1846,(R (R Z5133 u14 14) u78 78),Z1846,Z1846⟩,⟨(R u113 Z2510 113),Z6536,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3255,(R Z7654 u24 24),(R u65 Z227 65)⟩,⟨Z1307,(R (R Z4188 u14 14) u78 78),Z1307,Z1307⟩,⟨Z1976,Z5389,Z1976,Z1976⟩,⟨Z2648,(R (R Z6763 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R u79 Z557 79),Z3563,(R (R Z7795 u64 64) u128 128),(R u79 Z557 79)⟩,⟨(R Z1462 u76 76),Z4719,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u106 Z2180 106),Z5699,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2776,(R Z6889 u24 24),Z2776,Z2776⟩⟩,⟨⟨Z980,Z3760,Z980,Z980⟩,⟨(R u80 Z1649 80),(R Z4866 u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2301 45),(R (R Z6097 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u49 Z2895 49),Z7208,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3074 u28 28) u64 64),(R (R Z7545 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R Z1170 u24 24),(R Z4047 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1862,(R (R Z5153 u14 14) u78 78),Z1862,Z1862⟩,⟨(R u49 Z2527 49),Z6592,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3337,(R Z7678 u24 24),(R (R Z295 u72 72) u78 78)⟩,⟨Z1349,Z4356,Z1349,Z1349⟩,⟨(R u39 Z2035 39),Z5472,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2670,Z6810,Z2670,Z2670⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z3616,(R (R Z7831 u64 64) u128 128),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1489 93),(R (R (R Z4765 u14 14) u72 72) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2211,Z5760,Z2211,Z2211⟩,⟨(R u39 Z2795 39),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z1018,Z3801,Z1018,Z1018⟩,⟨(R Z1737 u42 42),(R (R Z5075 u14 14) u78 78),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u109 Z2323 109),(R Z6248 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2964,(R (R Z7271 u64 64) u128 128),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3101 u128 128),(R Z7580 u28 28),(R u65 Z115 65)⟩,⟨Z1195,(R (R Z4143 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1925,(R (R Z5184 u14 14) u78 78),Z1925,Z1925⟩,⟨Z2574,(R (R Z6651 u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨Z360,Z3395,(R Z7713 u28 28),Z360⟩,⟨(R Z1384 u28 28),Z4556,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2056,Z5578,Z2056,Z2056⟩,⟨(R u113 Z2719 113),(R Z6832 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z906,Z3652,Z906,Z906⟩,⟨(R u93 Z1530 93),(R Z4808 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2237,Z5869,Z2237,Z2237⟩,⟨(R Z2834 u103 103),Z7039,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z1034,Z3845,Z1034,Z1034⟩,⟨Z1801,(R (R Z5093 u14 14) u78 78),Z1801,Z1801⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6424,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u106 Z2988 106),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3023,(R (R Z7396 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z1116 u24 24),Z3878,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1831,(R (R Z5117 u14 14) u78 78),Z1831,Z1831⟩,⟨(R u80 Z2479 80),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z177,(R Z3205 u128 128),(R (R Z7634 u24 24) u28 28),Z177⟩,⟨(R Z1253 u72 72),(R (R Z4174 u14 14) u78 78),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z1963,Z5373,Z1963,Z1963⟩,⟨(R u113 Z2616 113),Z6725,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3506,(R (R Z7758 u64 64) u128 128),(R u106 Z495 106)⟩,⟨Z1412,Z4620,Z1412,Z1412⟩,⟨(R u106 Z2164 106),Z5650,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2759,Z6864,Z2759,Z2759⟩⟩,⟨⟨Z953,Z3721,Z953,Z953⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z4839 u72 72),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2273,(R (R Z6028 u64 64) u128 128),Z2273,Z2273⟩,⟨Z2876,(R (R (R Z7127 u28 28) u64 64) u128 128),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3045,(R (R (R Z7521 u28 28) u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1139,(R Z4003 u72 72),Z1139,Z1139⟩,⟨Z1850,(R (R Z5137 u14 14) u78 78),Z1850,Z1850⟩,⟨(R u113 Z2514 113),Z6548,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z244 u77 77),(R Z3261 u128 128),(R Z7661 u24 24),(R Z244 u77 77)⟩,⟨(R Z1329 u28 28),Z4274,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u39 Z1996 39),Z5407,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2652,Z6771,Z2652,Z2652⟩⟩,⟨⟨(R u12 Z574 12),Z3572,(R (R Z7802 u64 64) u128 128),(R u12 Z574 12)⟩,⟨(R u29 Z1468 29),Z4732,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2185 106),Z5705,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2780,(R Z6947 u24 24),Z2780,Z2780⟩⟩,⟨⟨Z986,Z3764,Z986,Z986⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4873 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2306 45),(R Z6124 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u113 Z2928 113),Z7221,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3080,(R (R Z7551 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1175,(R (R Z4128 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1866,(R (R Z5159 u14 14) u78 78),Z1866,Z1866⟩,⟨(R u49 Z2531 49),Z6604,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3352,(R (R (R Z7687 u24 24) u64 64) u128 128),(R (R Z299 u72 72) u78 78)⟩,⟨Z1354,Z4384,Z1354,Z1354⟩,⟨(R u39 Z2039 39),Z5505,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2674,(R (R Z6817 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3620,(R (R Z7841 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),(R Z4786 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2215,Z5779,Z2215,Z2215⟩,⟨(R u39 Z2803 39),(R (R Z7000 u64 64) u128 128),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z1022,Z3813,Z1022,Z1022⟩,⟨(R u106 Z1752 106),(R (R Z5079 u14 14) u78 78),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u45 Z2331 45),Z6280,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z2971 u42 42),(R (R Z7282 u64 64) u128 128),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3105,Z7588,(R u65 Z125 65)⟩,⟨Z1199,(R (R Z4148 u14 14) u78 78),Z1199,Z1199⟩,⟨Z1937,(R (R Z5188 u14 14) u78 78),Z1937,Z1937⟩,⟨(R u49 Z2578 49),Z6664,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3417,(R (R (R Z7722 u28 28) u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨Z1390,Z4568,Z1390,Z1390⟩,⟨Z2073,Z5582,Z2073,Z2073⟩,⟨Z2734,Z6839,Z2734,Z2734⟩⟩,⟨⟨Z921,Z3672,Z921,Z921⟩,⟨Z1553,(R Z4813 u72 72),Z1553,Z1553⟩,⟨Z2241,Z5964,Z2241,Z2241⟩,⟨(R Z2839 u103 103),(R Z7084 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z1038,Z3855,Z1038,Z1038⟩,⟨(R Z1814 u103 103),(R (R Z5099 u14 14) u78 78),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u109 Z2411 109),Z6440,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u106 Z2992 106),(R Z7351 u28 28),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3030,Z7492,(R u65 Z26 65)⟩,⟨Z1124,Z3882,Z1124,Z1124⟩,⟨Z1835,(R (R Z5123 u14 14) u78 78),Z1835,Z1835⟩,⟨(R u49 Z2499 49),(R Z6508 u28 28),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3209,(R (R Z7638 u24 24) u28 28),(R Z190 u72 72)⟩,⟨(R u29 Z1267 29),(R (R Z4179 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1967,Z5379,Z1967,Z1967⟩,⟨Z2633,(R Z6736 u24 24),Z2633,Z2633⟩⟩,⟨⟨(R u12 Z515 12),Z3531,Z7771,(R u12 Z515 12)⟩,⟨Z1444,Z4683,Z1444,Z1444⟩,⟨(R u106 Z2171 106),Z5666,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2768,(R (R Z6873 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z959,Z3729,Z959,Z959⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z4847 u72 72),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u106 Z2280 106),(R Z6056 u24 24),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2885,(R (R Z7157 u64 64) u128 128),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3049,Z7527,(R u1 Z43 1)⟩,⟨Z1144,(R Z4016 u72 72),Z1144,Z1144⟩,⟨Z1854,(R (R Z5143 u14 14) u78 78),Z1854,Z1854⟩,⟨(R u113 Z2518 113),Z6564,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z260,Z3319,(R Z7665 u24 24),Z260⟩,⟨Z1337,Z4292,Z1337,Z1337⟩,⟨(R u39 Z2001 39),Z5411,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2662,(R Z6794 u24 24),Z2662,Z2662⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3578,(R (R Z7814 u64 64) u128 128),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1474 29),(R (R (R Z4755 u14 14) u72 72) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2189,Z5719,Z2189,Z2189⟩,⟨Z2784,(R Z6959 u24 24),Z2784,Z2784⟩⟩,⟨⟨Z993,Z3771,Z993,Z993⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4894 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2313 109),Z6160,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2942,(R Z7231 u24 24),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3087,(R (R Z7556 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1180,(R (R Z4132 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1870,(R (R Z5163 u14 14) u78 78),Z1870,Z1870⟩,⟨(R u113 Z2551 113),Z6620,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3372,(R Z7697 u28 28),(R u39 Z310 39)⟩,⟨Z1358,Z4468,Z1358,Z1358⟩,⟨Z2043,Z5527,Z2043,Z2043⟩,⟨Z2678,(R Z6821 u24 24),Z2678,Z2678⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3637,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),(R Z4795 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2224,Z5788,Z2224,Z2224⟩,⟨Z2809,Z7011,Z2809,Z2809⟩⟩,⟨⟨Z1026,Z3826,Z1026,Z1026⟩,⟨(R u106 Z1758 106),(R (R Z5085 u14 14) u78 78),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u109 Z2357 109),Z6368,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u106 Z2978 106),(R (R Z7319 u64 64) u128 128),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u45 (R u29 Z3125 29) 45),Z7597,(R u65 Z129 65)⟩,⟨Z1231,(R (R Z4154 u14 14) u78 78),Z1231,Z1231⟩,⟨Z1945,(R (R Z5192 u14 14) u78 78),Z1945,Z1945⟩,⟨(R u49 Z2588 49),Z6680,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3439,Z7733,(R u1 Z421 1)⟩,⟨Z1394,Z4580,Z1394,Z1394⟩,⟨(R (R Z2081 u72 72) u103 103),Z5596,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2743,Z6843,Z2743,Z2743⟩⟩,⟨⟨Z926,Z3680,Z926,Z926⟩,⟨(R u29 Z1564 29),(R Z4821 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u12 Z2249 12),(R Z5984 u24 24),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2846,Z7089,Z2846,Z2846⟩⟩,⟨⟨Z1042,Z3860,Z1042,Z1042⟩,⟨Z1819,(R (R Z5103 u14 14) u78 78),Z1819,Z1819⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z6452 u24 24) u28 28),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3002,Z7356,Z3002,Z3002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3009,(R (R Z7376 u64 64) u128 128),(R u1 Z6 1)⟩,⟨(R u93 Z1076 93),Z3866,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,(R (R Z5110 u14 14) u78 78),Z1824,Z1824⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6472 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u12 Z156 12),Z3158,Z7612,(R u12 Z156 12)⟩,⟨Z1240,(R (R Z4167 u14 14) u78 78),Z1240,Z1240⟩,⟨Z1951,Z5350,Z1951,Z1951⟩,⟨(R u113 Z2603 113),Z6704,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3495,Z7742,(R u65 Z446 65)⟩,⟨Z1405,Z4599,Z1405,Z1405⟩,⟨(R Z2107 u42 42),Z5613,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2749,(R (R Z6855 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z931,Z3690,Z931,Z931⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z4827 u72 72),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u12 Z2260 12),Z6004,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7095 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3035,(R Z7503 u24 24),(R u65 Z31 65)⟩,⟨Z1132,(R (R Z3903 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1843,(R (R Z5128 u14 14) u78 78),Z1843,Z1843⟩,⟨(R u113 Z2507 113),(R (R (R Z6529 u28 28) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z218,(R Z3234 u64 64),(R (R (R Z7651 u24 24) u64 64) u128 128),Z218⟩,⟨(R u93 Z1293 93),(R (R Z4184 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1973,Z5386,Z1973,Z1973⟩,⟨Z2645,(R Z6752 u24 24),Z2645,Z2645⟩⟩,⟨⟨Z554,Z3540,(R (R Z7786 u64 64) u128 128),Z554⟩,⟨Z1454,Z4710,Z1454,Z1454⟩,⟨(R u106 Z2177 106),Z5695,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2773,(R (R Z6882 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z969,Z3756,Z969,Z969⟩,⟨(R u80 Z1640 80),(R Z4863 u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2298 45),Z6080,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2891 u128 128),Z7182,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3055,Z7535,(R u65 Z64 65)⟩,⟨Z1161,(R Z4039 u72 72),Z1161,Z1161⟩,⟨Z1859,(R (R Z5148 u14 14) u78 78),Z1859,Z1859⟩,⟨(R u49 Z2524 49),Z6576,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,Z3331,(R Z7673 u24 24),Z283⟩,⟨Z1346,Z4332,Z1346,Z1346⟩,⟨(R u39 Z2032 39),Z5417,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2667,(R (R Z6805 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3613,Z7824,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1485 93),(R (R (R Z4762 u14 14) u72 72) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2205,Z5755,Z2205,Z2205⟩,⟨Z2791,(R Z6975 u24 24),Z2791,Z2791⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z3795,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R Z1734 u42 42),(R Z4903 u72 72),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u109 Z2319 109),Z6200,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2957,(R (R (R Z7247 u28 28) u64 64) u128 128),Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3098,(R Z7571 u24 24),(R u1 Z102 1)⟩,⟨Z1190,(R (R Z4139 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u109 Z1906 109),(R (R Z5181 u14 14) u78 78),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2556 113),Z6640,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3385,(R Z7707 u28 28),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1381 u28 28),Z4511,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2048,Z5572,Z2048,Z2048⟩,⟨(R u113 Z2708 113),(R Z6829 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z897,Z3647,Z897,Z897⟩,⟨(R u29 Z1509 29),(R Z4801 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2233,Z5856,Z2233,Z2233⟩,⟨Z2822,(R (R Z7026 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z1031,Z3837,Z1031,Z1031⟩,⟨Z1789,(R (R Z5090 u14 14) u78 78),Z1789,Z1789⟩,⟨(R u45 Z2383 45),Z6412,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2985,(R (R Z7332 u24 24) u28 28),Z2985,Z2985⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3016,(R (R Z7387 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1091,Z3875,Z1091,Z1091⟩,⟨Z1828,(R (R Z5114 u14 14) u78 78),Z1828,Z1828⟩,⟨(R u80 Z2470 80),(R Z6488 u24 24),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z160,(R Z3181 u64 64),Z7621,Z160⟩,⟨(R Z1250 u72 72),(R (R Z4171 u14 14) u78 78),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z1957,Z5358,Z1957,Z1957⟩,⟨(R u113 Z2613 113),Z6721,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3501,Z7749,(R u12 Z462 12)⟩,⟨Z1409,Z4616,Z1409,Z1409⟩,⟨(R u109 Z2121 109),Z5643,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2754,Z6861,Z2754,Z2754⟩⟩,⟨⟨Z936,Z3716,Z936,Z936⟩,⟨(R u93 Z1592 93),(R Z4835 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u106 Z2269 106),Z6020,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2870,(R Z7110 u24 24),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3042,(R Z7513 u28 28),(R u1 Z36 1)⟩,⟨Z1136,(R (R (R Z3980 u14 14) u72 72) u78 78),Z1136,Z1136⟩,⟨Z1847,(R (R Z5134 u14 14) u78 78),Z1847,Z1847⟩,⟨(R u113 Z2511 113),Z6540,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3258 u128 128),(R Z7655 u24 24),(R u65 Z232 65)⟩,⟨Z1315,Z4256,Z1315,Z1315⟩,⟨(R u39 Z1983 39),Z5403,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2649,Z6765,Z2649,Z2649⟩⟩,⟨⟨(R Z562 u76 76),Z3564,(R (R Z7796 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R Z1463 u76 76),Z4720,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u106 Z2182 106),Z5700,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2777,Z6894,Z2777,Z2777⟩⟩,⟨⟨Z983,Z3761,Z983,Z983⟩,⟨(R Z1654 u128 128),(R Z4867 u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2302 45),(R (R Z6100 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2916,Z7211,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3075 u28 28) u64 64),Z7546,(R u65 Z68 65)⟩,⟨(R Z1171 u24 24),(R (R Z4125 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1863,(R (R Z5154 u14 14) u78 78),Z1863,Z1863⟩,⟨(R u49 Z2528 49),Z6596,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3339,(R (R (R Z7681 u24 24) u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1350,Z4358,Z1350,Z1350⟩,⟨(R u39 Z2036 39),Z5476,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2671,Z6811,Z2671,Z2671⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z3617,(R (R Z7832 u64 64) u128 128),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u93 Z1490 93),(R (R (R Z4766 u14 14) u72 72) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2212,Z5775,Z2212,Z2212⟩,⟨Z2796,(R Z6984 u28 28),Z2796,Z2796⟩⟩,⟨⟨Z1019,Z3809,Z1019,Z1019⟩,⟨(R u106 Z1749 106),(R (R Z5076 u14 14) u78 78),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u109 Z2325 109),Z6256,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z2967 u42 42),Z7273,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3102,(R Z7581 u28 28),(R u65 Z116 65)⟩,⟨Z1196,(R (R Z4144 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1930,(R (R Z5185 u14 14) u78 78),Z1930,Z1930⟩,⟨Z2575,(R (R Z6652 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z366,Z3397,(R Z7716 u28 28),Z366⟩,⟨(R Z1385 u28 28),Z4565,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2067,Z5579,Z2067,Z2067⟩,⟨(R u113 Z2720 113),(R Z6833 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z907,Z3656,Z907,Z907⟩,⟨(R u93 Z1531 93),(R Z4809 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2238,(R (R Z5950 u64 64) u128 128),Z2238,Z2238⟩,⟨(R Z2836 u103 103),Z7054,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z1035,Z3847,Z1035,Z1035⟩,⟨Z1811,(R (R Z5096 u14 14) u78 78),Z1811,Z1811⟩,⟨(R u45 Z2394 45),Z6428,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u106 Z2989 106),(R Z7344 u28 28),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3026,(R (R Z7397 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z1117 u24 24),Z3879,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1832,(R (R Z5118 u14 14) u78 78),Z1832,Z1832⟩,⟨(R Z2482 u128 128),(R Z6496 u28 28),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z183,(R Z3206 u128 128),(R (R Z7635 u24 24) u28 28),Z183⟩,⟨Z1254,(R (R Z4175 u14 14) u78 78),Z1254,Z1254⟩,⟨Z1964,Z5376,Z1964,Z1964⟩,⟨(R u113 Z2617 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u106 Z505 106),Z3512,(R (R Z7762 u64 64) u128 128),(R u106 Z505 106)⟩,⟨Z1440,Z4679,Z1440,Z1440⟩,⟨(R u106 Z2165 106),Z5652,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2762,(R (R Z6868 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z954,Z3722,Z954,Z954⟩,⟨Z1606,(R Z4840 u72 72),Z1606,Z1606⟩,⟨Z2274,Z6032,Z2274,Z2274⟩,⟨Z2878,(R (R Z7144 u64 64) u128 128),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3046,Z7522,(R u1 Z40 1)⟩,⟨Z1140,(R Z4011 u72 72),Z1140,Z1140⟩,⟨Z1851,(R (R Z5138 u14 14) u78 78),Z1851,Z1851⟩,⟨(R u113 Z2515 113),Z6552,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3263,(R Z7662 u24 24),Z247⟩,⟨(R Z1330 u28 28),Z4276,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u39 Z1998 39),Z5408,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2659,Z6773,Z2659,Z2659⟩⟩,⟨⟨(R u12 Z580 12),Z3574,Z7803,(R u12 Z580 12)⟩,⟨(R u29 Z1469 29),(R (R (R Z4752 u14 14) u72 72) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u106 Z2186 106),Z5707,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2781,Z6950,Z2781,Z2781⟩⟩,⟨⟨Z988,Z3765,Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4874 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2308 45),Z6132,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u113 Z2933 113),(R (R Z7227 u24 24) u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z87,Z3081,Z7552,Z87⟩,⟨Z1177,(R (R Z4129 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1867,(R (R Z5160 u14 14) u78 78),Z1867,Z1867⟩,⟨(R u49 Z2532 49),Z6608,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3357,(R Z7689 u28 28),Z300⟩,⟨Z1355,Z4432,Z1355,Z1355⟩,⟨(R u39 Z2040 39),Z5516,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2675,(R (R Z6818 u24 24) u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3632,(R (R Z7842 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1497 93),(R Z4787 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2219,Z5783,Z2219,Z2219⟩,⟨(R u39 Z2804 39),Z7003,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z1023,Z3814,Z1023,Z1023⟩,⟨(R u106 Z1753 106),(R (R Z5082 u14 14) u78 78),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u45 Z2332 45),Z6284,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z2972 u42 42),Z7307,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u45 (R u29 Z3115 29) 45),Z7589,(R u65 Z126 65)⟩,⟨Z1200,(R (R Z4150 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1940,(R (R Z5189 u14 14) u78 78),Z1940,Z1940⟩,⟨(R u49 Z2579 49),Z6668,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3432,(R (R (R Z7726 u28 28) u64 64) u128 128),(R (R Z378 u16 16) u24 24)⟩,⟨Z1391,Z4573,Z1391,Z1391⟩,⟨(R (R Z2078 u72 72) u103 103),Z5584,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2736,Z6840,Z2736,Z2736⟩⟩,⟨⟨Z922,Z3675,Z922,Z922⟩,⟨(R u29 Z1554 29),(R Z4814 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2242,Z5968,Z2242,Z2242⟩,⟨Z2840,Z7085,Z2840,Z2840⟩⟩,⟨⟨Z1039,Z3857,Z1039,Z1039⟩,⟨Z1815,(R (R Z5100 u14 14) u78 78),Z1815,Z1815⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6444,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z2994,(R (R (R Z7352 u28 28) u64 64) u128 128),Z2994,Z2994⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3031,Z7494,(R u65 Z27 65)⟩,⟨Z1125,Z3883,Z1125,Z1125⟩,⟨Z1836,(R (R Z5124 u14 14) u78 78),Z1836,Z1836⟩,⟨(R u49 Z2500 49),(R Z6512 u28 28),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3211,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),(R Z191 u76 76)⟩,⟨(R u93 Z1281 93),(R (R Z4180 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1968,Z5380,Z1968,Z1968⟩,⟨Z2639,(R Z6737 u28 28),Z2639,Z2639⟩⟩,⟨⟨(R u12 Z516 12),Z3533,(R (R Z7775 u64 64) u128 128),(R u12 Z516 12)⟩,⟨Z1446,Z4684,Z1446,Z1446⟩,⟨(R u106 Z2172 106),Z5668,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2769,Z6874,Z2769,Z2769⟩⟩,⟨⟨Z960,Z3733,Z960,Z960⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z4848 u72 72),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u106 Z2282 106),(R Z6060 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z2887 u128 128),Z7158,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3050,(R (R Z7530 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1145,(R Z4027 u72 72),Z1145,Z1145⟩,⟨Z1855,(R (R Z5144 u14 14) u78 78),Z1855,Z1855⟩,⟨(R u113 Z2519 113),(R (R Z6565 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z263,Z3320,(R (R (R Z7666 u24 24) u64 64) u128 128),Z263⟩,⟨Z1341,Z4296,Z1341,Z1341⟩,⟨(R u39 Z2002 39),Z5412,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2663,(R Z6795 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3579,(R (R Z7817 u64 64) u128 128),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1475 29),(R (R (R Z4756 u14 14) u72 72) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2197,Z5721,Z2197,Z2197⟩,⟨Z2785,Z6966,Z2785,Z2785⟩⟩,⟨⟨Z999,Z3773,Z999,Z999⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4896 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2314 109),(R (R Z6168 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2946,(R Z7232 u24 24),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3088,Z7562,(R u1 Z92 1)⟩,⟨Z1181,(R (R Z4134 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1871,(R (R Z5164 u14 14) u78 78),Z1871,Z1871⟩,⟨(R u113 Z2552 113),Z6624,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3373,(R Z7698 u28 28),(R u39 Z316 39)⟩,⟨Z1359,Z4475,Z1359,Z1359⟩,⟨Z2044,Z5531,Z2044,Z2044⟩,⟨Z2679,(R Z6822 u24 24),Z2679,Z2679⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3639,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),(R Z4796 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2225,Z5803,Z2225,Z2225⟩,⟨Z2815,(R (R Z7015 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z1027,Z3827,Z1027,Z1027⟩,⟨Z1761,(R (R Z5086 u14 14) u78 78),Z1761,Z1761⟩,⟨(R u109 Z2358 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2979,Z7322,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u109 (R u93 Z3141 93) 109),Z7598,(R u65 Z130 65)⟩,⟨Z1232,(R (R Z4155 u14 14) u78 78),Z1232,Z1232⟩,⟨Z1946,Z5317,Z1946,Z1946⟩,⟨(R u49 Z2589 49),(R (R Z6688 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z429,Z3488,Z7734,Z429⟩,⟨Z1395,Z4584,Z1395,Z1395⟩,⟨(R Z2082 u72 72),Z5598,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2744,(R (R Z6847 u64 64) u128 128),Z2744,Z2744⟩⟩,⟨⟨Z927,Z3682,Z927,Z927⟩,⟨(R u29 Z1566 29),(R Z4822 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2250,(R Z5988 u28 28),Z2250,Z2250⟩,⟨Z2852,Z7091,Z2852,Z2852⟩⟩,⟨⟨(R u29 Z1044 29),Z3861,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,(R (R Z5104 u14 14) u78 78),Z1820,Z1820⟩,⟨Z2435,(R Z6456 u24 24),Z2435,Z2435⟩,⟨Z3003,(R (R Z7361 u64 64) u128 128),Z3003,Z3003⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3011,Z7378,(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),Z3868,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,(R (R Z5111 u14 14) u78 78),Z1825,Z1825⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6476 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z157,Z3175,Z7613,Z157⟩,⟨Z1242,(R (R Z4168 u14 14) u78 78),Z1242,Z1242⟩,⟨Z1953,Z5351,Z1953,Z1953⟩,⟨(R u113 Z2604 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3496,Z7743,(R u65 Z447 65)⟩,⟨Z1406,Z4608,Z1406,Z1406⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5615,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2750,Z6856,Z2750,Z2750⟩⟩,⟨⟨Z932,Z3691,Z932,Z932⟩,⟨(R u93 Z1583 93),(R Z4828 u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u12 Z2261 12),Z6008,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7096 u28 28),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3037,(R Z7505 u24 24),(R u65 Z32 65)⟩,⟨Z1133,Z3958,Z1133,Z1133⟩,⟨Z1844,(R (R Z5129 u14 14) u78 78),Z1844,Z1844⟩,⟨(R u113 Z2508 113),(R (R (R Z6531 u28 28) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3235 u64 64),(R Z7652 u24 24),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),(R (R Z4186 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1974,Z5387,Z1974,Z1974⟩,⟨Z2646,Z6756,Z2646,Z2646⟩⟩,⟨⟨(R u79 Z555 79),Z3542,(R (R Z7790 u64 64) u128 128),(R u79 Z555 79)⟩,⟨Z1457,Z4712,Z1457,Z1457⟩,⟨(R u106 Z2178 106),Z5697,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2774,(R (R Z6883 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z970,Z3758,Z970,Z970⟩,⟨(R u80 Z1644 80),(R Z4864 u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2299 45),Z6084,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2892 u128 128),(R (R Z7187 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3060,Z7537,(R u65 Z65 65)⟩,⟨Z1167,(R Z4041 u72 72),Z1167,Z1167⟩,⟨Z1860,(R (R Z5151 u14 14) u78 78),Z1860,Z1860⟩,⟨(R u49 Z2525 49),Z6580,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z3333,(R Z7674 u24 24),Z292⟩,⟨Z1347,Z4336,Z1347,Z1347⟩,⟨(R u39 Z2033 39),Z5430,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2668,(R Z6806 u24 24),Z2668,Z2668⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3614,(R (R Z7826 u64 64) u128 128),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z4763 u14 14) u72 72) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2209,Z5757,Z2209,Z2209⟩,⟨Z2792,(R Z6977 u24 24),Z2792,Z2792⟩⟩,⟨⟨Z1016,Z3799,Z1016,Z1016⟩,⟨Z1735,(R (R Z5073 u14 14) u78 78),Z1735,Z1735⟩,⟨(R u109 Z2320 109),Z6216,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2959,Z7259,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3099 u128 128),(R Z7572 u24 24),(R u1 Z103 1)⟩,⟨Z1192,(R (R Z4140 u14 14) u78 78),Z1192,Z1192⟩,⟨(R Z1920 u103 103),(R (R Z5182 u14 14) u78 78),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2557 113),Z6644,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3392,(R Z7708 u28 28),Z354⟩,⟨(R Z1382 u28 28),Z4518,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2049,Z5574,Z2049,Z2049⟩,⟨(R u113 Z2713 113),(R Z6830 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z900,Z3649,Z900,Z900⟩,⟨(R u93 Z1527 93),(R Z4803 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2235,Z5858,Z2235,Z2235⟩,⟨Z2828,(R (R Z7030 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨Z1032,Z3842,Z1032,Z1032⟩,⟨Z1799,(R (R Z5091 u14 14) u78 78),Z1799,Z1799⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6416,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u106 Z2986 106),(R Z7335 u24 24),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3017,(R (R Z7391 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1095,Z3876,Z1095,Z1095⟩,⟨Z1829,(R (R Z5115 u14 14) u78 78),Z1829,Z1829⟩,⟨(R u80 Z2474 80),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u12 Z161 12),(R Z3182 u64 64),(R (R Z7622 u64 64) u128 128),(R u12 Z161 12)⟩,⟨(R Z1251 u72 72),(R (R Z4172 u14 14) u78 78),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1961,Z5361,Z1961,Z1961⟩,⟨(R u113 Z2614 113),Z6722,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z473 12),Z3503,(R (R Z7753 u64 64) u128 128),(R u12 Z473 12)⟩,⟨Z1410,Z4618,Z1410,Z1410⟩,⟨(R u109 Z2122 109),Z5648,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2755,(R (R Z6862 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨Z941,Z3718,Z941,Z941⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z4836 u72 72),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u106 Z2270 106),Z6024,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2872,(R Z7112 u24 24),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3043,(R Z7515 u28 28),(R u1 Z37 1)⟩,⟨Z1137,(R Z3988 u72 72),Z1137,Z1137⟩,⟨Z1848,(R (R Z5135 u14 14) u78 78),Z1848,Z1848⟩,⟨(R u113 Z2512 113),Z6541,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3259 u128 128),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1316,Z4264,Z1316,Z1316⟩,⟨(R u39 Z1984 39),Z5404,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2650,Z6766,Z2650,Z2650⟩⟩,⟨⟨(R u12 Z567 12),Z3566,Z7797,(R u12 Z567 12)⟩,⟨(R Z1464 u76 76),Z4722,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u106 Z2183 106),Z5701,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2778,(R Z6920 u24 24),Z2778,Z2778⟩⟩,⟨⟨Z984,Z3762,Z984,Z984⟩,⟨Z1659,(R Z4871 u72 72),Z1659,Z1659⟩,⟨(R u45 Z2303 45),Z6116,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u113 Z2921 113),(R Z7215 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3077 u28 28) u64 64),Z7548,(R u65 Z69 65)⟩,⟨(R Z1172 u24 24),(R (R Z4126 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1864,(R (R Z5155 u14 14) u78 78),Z1864,Z1864⟩,⟨(R u49 Z2529 49),(R (R Z6597 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3341,(R (R (R Z7684 u24 24) u64 64) u128 128),(R (R Z297 u72 72) u78 78)⟩,⟨Z1352,Z4364,Z1352,Z1352⟩,⟨(R u39 Z2037 39),Z5479,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2672,Z6813,Z2672,Z2672⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z3618,Z7833,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1492 93),(R (R (R Z4767 u14 14) u72 72) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2213,Z5776,Z2213,Z2213⟩,⟨(R u39 Z2797 39),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z1020,Z3810,Z1020,Z1020⟩,⟨Z1750,(R (R Z5077 u14 14) u78 78),Z1750,Z1750⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6268,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z2969 u42 42),(R (R Z7277 u64 64) u128 128),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3103 u128 128),(R Z7583 u28 28),(R u65 Z117 65)⟩,⟨Z1197,(R (R Z4146 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1935,(R (R Z5186 u14 14) u78 78),Z1935,Z1935⟩,⟨(R u49 Z2576 49),Z6656,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3399,(R (R (R Z7717 u28 28) u64 64) u128 128),(R (R Z374 u16 16) u24 24)⟩,⟨Z1386,Z4566,Z1386,Z1386⟩,⟨Z2068,Z5580,Z2068,Z2068⟩,⟨(R u113 Z2726 113),(R Z6834 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z908,Z3658,Z908,Z908⟩,⟨(R u93 Z1533 93),(R Z4811 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2239,Z5956,Z2239,Z2239⟩,⟨(R Z2837 u103 103),(R (R Z7067 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z1036,Z3848,Z1036,Z1036⟩,⟨(R Z1812 u103 103),(R (R Z5097 u14 14) u78 78),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6432,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z2990,(R Z7345 u28 28),Z2990,Z2990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3028,(R Z7489 u24 24),(R u65 Z24 65)⟩,⟨(R Z1119 u24 24),Z3880,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1833,(R (R Z5121 u14 14) u78 78),Z1833,Z1833⟩,⟨(R u49 Z2492 49),(R Z6500 u28 28),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z3207 u128 128),(R (R Z7636 u24 24) u28 28),(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),(R (R Z4176 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1965,Z5377,Z1965,Z1965⟩,⟨Z2626,Z6734,Z2626,Z2626⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3527,Z7769,(R (R Z506 u76 76) u78 78)⟩,⟨Z1441,Z4680,Z1441,Z1441⟩,⟨(R u106 Z2166 106),Z5654,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2763,Z6869,Z2763,Z2763⟩⟩,⟨⟨Z957,Z3724,Z957,Z957⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z4845 u72 72),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨Z2276,Z6036,Z2276,Z2276⟩,⟨Z2879,(R (R Z7151 u64 64) u128 128),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3047,Z7524,(R u1 Z41 1)⟩,⟨Z1142,(R Z4012 u72 72),Z1142,Z1142⟩,⟨Z1852,(R (R Z5139 u14 14) u78 78),Z1852,Z1852⟩,⟨(R u113 Z2516 113),Z6556,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z251,Z3317,(R Z7663 u24 24),Z251⟩,⟨Z1335,Z4277,Z1335,Z1335⟩,⟨(R u39 Z1999 39),Z5409,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2660,Z6774,Z2660,Z2660⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3575,(R (R Z7807 u64 64) u128 128),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1470 29),(R (R (R Z4753 u14 14) u72 72) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2187 106),Z5708,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2782,Z6952,Z2782,Z2782⟩⟩,⟨⟨Z989,Z3767,Z989,Z989⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4875 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2310 45),Z6148,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u113 Z2934 113),(R Z7228 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z88,Z3082,Z7553,Z88⟩,⟨Z1178,(R (R Z4130 u14 14) u78 78),Z1178,Z1178⟩,⟨Z1868,(R (R Z5161 u14 14) u78 78),Z1868,Z1868⟩,⟨(R u113 Z2549 113),Z6612,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u39 Z304 39),Z3359,(R Z7691 u28 28),(R u39 Z304 39)⟩,⟨Z1356,Z4448,Z1356,Z1356⟩,⟨Z2041,Z5518,Z2041,Z2041⟩,⟨Z2676,(R Z6819 u24 24),Z2676,Z2676⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3633,(R (R Z7845 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4790 u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2222,Z5784,Z2222,Z2222⟩,⟨(R u39 Z2806 39),(R (R Z7008 u64 64) u128 128),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z1024,Z3818,Z1024,Z1024⟩,⟨(R u106 Z1755 106),(R (R Z5083 u14 14) u78 78),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u45 Z2337 45),(R (R Z6292 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2973,Z7311,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u45 (R u29 Z3121 29) 45),Z7591,(R u65 Z127 65)⟩,⟨Z1228,(R (R Z4151 u14 14) u78 78),Z1228,Z1228⟩,⟨Z1941,(R (R Z5190 u14 14) u78 78),Z1941,Z1941⟩,⟨(R u49 Z2586 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3434,(R (R (R Z7729 u28 28) u64 64) u128 128),(R (R Z379 u16 16) u24 24)⟩,⟨Z1392,Z4576,Z1392,Z1392⟩,⟨(R (R Z2079 u72 72) u103 103),Z5585,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2737,Z6841,Z2737,Z2737⟩⟩,⟨⟨Z923,Z3677,Z923,Z923⟩,⟨(R u29 Z1555 29),(R Z4816 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2247,Z5976,Z2247,Z2247⟩,⟨Z2841,Z7086,Z2841,Z2841⟩⟩,⟨⟨Z1040,Z3858,Z1040,Z1040⟩,⟨(R Z1817 u103 103),(R (R Z5101 u14 14) u78 78),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u109 Z2420 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z2999,Z7353,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3032,Z7496,(R u65 Z28 65)⟩,⟨Z1127,Z3884,Z1127,Z1127⟩,⟨Z1837,(R (R Z5125 u14 14) u78 78),Z1837,Z1837⟩,⟨(R u49 Z2502 49),(R Z6516 u28 28),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3228,(R Z7643 u24 24),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),(R (R Z4181 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,Z5381,Z1969,Z1969⟩,⟨Z2640,Z6742,Z2640,Z2640⟩⟩,⟨⟨(R u12 Z522 12),Z3536,Z7776,(R u12 Z522 12)⟩,⟨Z1448,Z4686,Z1448,Z1448⟩,⟨(R u106 Z2174 106),Z5670,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2770,Z6875,Z2770,Z2770⟩⟩,⟨⟨Z962,Z3735,Z962,Z962⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z4850 u72 72),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2285,Z6064,Z2285,Z2285⟩,⟨(R Z2888 u128 128),(R (R Z7169 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3051,Z7532,(R u1 Z45 1)⟩,⟨Z1146,(R Z4035 u72 72),Z1146,Z1146⟩,⟨Z1856,(R (R Z5145 u14 14) u78 78),Z1856,Z1856⟩,⟨(R u113 Z2521 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3325,(R Z7667 u24 24),(R Z269 u14 14)⟩,⟨Z1343,Z4308,Z1343,Z1343⟩,⟨(R u39 Z2003 39),Z5413,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2664,Z6799,Z2664,Z2664⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3589,Z7818,(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1477 29),(R (R (R Z4757 u14 14) u72 72) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2198,Z5723,Z2198,Z2198⟩,⟨Z2786,(R (R Z6971 u24 24) u28 28),Z2786,Z2786⟩⟩,⟨⟨Z1005,Z3774,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4899 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2315 109),Z6184,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2947,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3092,(R (R Z7567 u24 24) u28 28),(R u1 Z99 1)⟩,⟨Z1184,(R (R Z4135 u14 14) u78 78),Z1184,Z1184⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5178 u14 14) u78 78),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2553 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3375,(R Z7703 u28 28),(R Z321 u15 15)⟩,⟨Z1360,Z4476,Z1360,Z1360⟩,⟨Z2045,Z5537,Z2045,Z2045⟩,⟨Z2680,(R Z6823 u24 24),Z2680,Z2680⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3641,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1504 29),(R Z4797 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2229,Z5807,Z2229,Z2229⟩,⟨Z2817,Z7017,Z2817,Z2817⟩⟩,⟨⟨Z1028,Z3829,Z1028,Z1028⟩,⟨Z1765,(R (R Z5087 u14 14) u78 78),Z1765,Z1765⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6404 u24 24),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u106 Z2982 106),Z7323,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨Z141,(R u109 (R u93 Z3147 93) 109),(R (R Z7604 u64 64) u128 128),Z141⟩,⟨Z1234,(R (R Z4156 u14 14) u78 78),Z1234,Z1234⟩,⟨Z1947,Z5335,Z1947,Z1947⟩,⟨(R u49 Z2590 49),Z6692,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3489,Z7735,(R u65 Z434 65)⟩,⟨Z1396,Z4587,Z1396,Z1396⟩,⟨Z2083,Z5603,Z2083,Z2083⟩,⟨Z2745,Z6848,Z2745,Z2745⟩⟩,⟨⟨Z928,Z3684,Z928,Z928⟩,⟨(R u29 Z1568 29),(R Z4823 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u12 Z2251 12),Z5992,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2861 u64 64),Z7092,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u29 Z1056 29),Z3862,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1821,(R (R Z5105 u14 14) u78 78),Z1821,Z1821⟩,⟨(R Z2456 u64 64),(R Z6460 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3005,Z7362,Z3005,Z3005⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3012,(R (R Z7382 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u93 Z1082 93),Z3873,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,(R (R Z5112 u14 14) u78 78),Z1826,Z1826⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6480 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u12 Z158 12),(R Z3179 u64 64),(R (R Z7617 u64 64) u128 128),(R u12 Z158 12)⟩,⟨Z1245,(R (R Z4169 u14 14) u78 78),Z1245,Z1245⟩,⟨Z1954,Z5353,Z1954,Z1954⟩,⟨(R u113 Z2605 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3498,(R (R Z7747 u64 64) u128 128),(R Z455 u77 77)⟩,⟨Z1407,Z4610,Z1407,Z1407⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5616,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2751,Z6857,Z2751,Z2751⟩⟩,⟨⟨Z933,Z3694,Z933,Z933⟩,⟨(R u93 Z1590 93),(R Z4833 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u12 Z2262 12),Z6012,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2867,Z7101,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3038,(R Z7506 u24 24),(R u65 Z34 65)⟩,⟨Z1134,(R (R (R Z3978 u14 14) u72 72) u78 78),Z1134,Z1134⟩,⟨Z1845,(R (R Z5132 u14 14) u78 78),Z1845,Z1845⟩,⟨(R u113 Z2509 113),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3237,(R Z7653 u24 24),(R u65 Z226 65)⟩,⟨Z1304,(R (R Z4187 u14 14) u78 78),Z1304,Z1304⟩,⟨Z1975,Z5388,Z1975,Z1975⟩,⟨Z2647,Z6759,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z556 79),Z3543,(R (R Z7793 u64 64) u128 128),(R u79 Z556 79)⟩,⟨(R Z1460 u76 76),Z4716,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u106 Z2179 106),Z5698,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2775,Z6887,Z2775,Z2775⟩⟩,⟨⟨Z979,Z3759,Z979,Z979⟩,⟨(R u80 Z1646 80),(R Z4865 u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2300 45),Z6092,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2893,Z7206,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3066,(R (R Z7538 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R Z1169 u24 24),(R Z4044 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1861,(R (R Z5152 u14 14) u78 78),Z1861,Z1861⟩,⟨(R u49 Z2526 49),Z6584,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3335,(R (R (R Z7677 u24 24) u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨Z1348,Z4346,Z1348,Z1348⟩,⟨(R u39 Z2034 39),Z5438,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2669,(R Z6807 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z3615,(R (R Z7829 u64 64) u128 128),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u93 Z1488 93),(R (R (R Z4764 u14 14) u72 72) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2210,Z5759,Z2210,Z2210⟩,⟨Z2794,(R Z6980 u24 24),Z2794,Z2794⟩⟩,⟨⟨Z1017,Z3800,Z1017,Z1017⟩,⟨(R Z1736 u42 42),(R (R Z5074 u14 14) u78 78),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u109 Z2322 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2961,(R (R Z7264 u64 64) u128 128),Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3100 u128 128),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1193,(R (R Z4142 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1924,(R (R Z5183 u14 14) u78 78),Z1924,Z1924⟩,⟨(R u113 Z2558 113),(R (R Z6649 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,Z3393,(R (R (R Z7711 u28 28) u64 64) u128 128),Z357⟩,⟨(R Z1383 u28 28),Z4554,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2050,Z5577,Z2050,Z2050⟩,⟨(R u113 Z2714 113),(R Z6831 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z901,Z3651,Z901,Z901⟩,⟨(R u93 Z1528 93),(R Z4804 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2236,Z5864,Z2236,Z2236⟩,⟨Z2831,(R (R Z7036 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨Z1033,Z3843,Z1033,Z1033⟩,⟨Z1800,(R (R Z5092 u14 14) u78 78),Z1800,Z1800⟩,⟨(R u45 Z2385 45),Z6420,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z2987,(R Z7336 u24 24),Z2987,Z2987⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3018,(R (R Z7394 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1114,Z3877,Z1114,Z1114⟩,⟨Z1830,(R (R Z5116 u14 14) u78 78),Z1830,Z1830⟩,⟨(R u80 Z2476 80),(R (R (R Z6491 u24 24) u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z164,Z3183,(R (R Z7633 u24 24) u28 28),Z164⟩,⟨(R Z1252 u72 72),(R (R Z4173 u14 14) u78 78),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z1962,Z5368,Z1962,Z1962⟩,⟨(R u113 Z2615 113),Z6724,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z3505,Z7754,(R (R Z484 u14 14) u42 42)⟩,⟨Z1411,Z4619,Z1411,Z1411⟩,⟨(R u109 Z2128 109),Z5649,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2757,Z6863,Z2757,Z2757⟩⟩,⟨⟨Z945,Z3719,Z945,Z945⟩,⟨(R u93 Z1594 93),(R Z4837 u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u106 Z2271 106),(R (R Z6025 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2873,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3044,(R Z7519 u28 28),(R u1 Z38 1)⟩,⟨Z1138,(R Z3992 u72 72),Z1138,Z1138⟩,⟨Z1849,(R (R Z5136 u14 14) u78 78),Z1849,Z1849⟩,⟨(R u113 Z2513 113),Z6544,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3260 u128 128),(R Z7660 u24 24),(R u65 Z239 65)⟩,⟨Z1327,Z4268,Z1327,Z1327⟩,⟨(R u39 Z1987 39),Z5405,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2651,(R Z6767 u24 24),Z2651,Z2651⟩⟩,⟨⟨(R u12 Z569 12),Z3568,Z7798,(R u12 Z569 12)⟩,⟨(R Z1465 u76 76),Z4727,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u106 Z2184 106),Z5703,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2779,(R (R Z6931 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z985,Z3763,Z985,Z985⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4872 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2305 45),Z6120,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u113 Z2927 113),Z7218,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3078 u28 28) u64 64),Z7549,(R u65 Z70 65)⟩,⟨(R Z1173 u24 24),(R (R Z4127 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1865,(R (R Z5156 u14 14) u78 78),Z1865,Z1865⟩,⟨(R u49 Z2530 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3351,(R (R (R Z7686 u24 24) u64 64) u128 128),(R Z298 u78 78)⟩,⟨Z1353,Z4382,Z1353,Z1353⟩,⟨(R u39 Z2038 39),Z5480,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2673,Z6816,Z2673,Z2673⟩⟩,⟨⟨Z830,Z3619,Z7834,Z830⟩,⟨(R u93 Z1493 93),(R Z4785 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2214,Z5778,Z2214,Z2214⟩,⟨(R u39 Z2801 39),Z6994,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z1021,Z3811,Z1021,Z1021⟩,⟨Z1751,(R (R Z5078 u14 14) u78 78),Z1751,Z1751⟩,⟨Z2329,Z6276,Z2329,Z2329⟩,⟨(R Z2970 u42 42),Z7278,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3104 u128 128),(R (R (R Z7587 u28 28) u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1198,(R (R Z4147 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1936,(R (R Z5187 u14 14) u78 78),Z1936,Z1936⟩,⟨(R u49 Z2577 49),Z6660,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3403,(R Z7718 u28 28),(R Z375 u16 16)⟩,⟨Z1388,Z4567,Z1388,Z1388⟩,⟨Z2070,Z5581,Z2070,Z2070⟩,⟨Z2731,(R (R (R Z6838 u28 28) u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z920,Z3660,Z920,Z920⟩,⟨(R u93 Z1535 93),(R Z4812 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2240,Z5960,Z2240,Z2240⟩,⟨(R Z2838 u103 103),Z7082,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z1037,Z3854,Z1037,Z1037⟩,⟨(R Z1813 u103 103),(R (R Z5098 u14 14) u78 78),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 Z2409 109),Z6436,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u106 Z2991 106),(R Z7346 u28 28),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3029,(R Z7490 u28 28),(R u65 Z25 65)⟩,⟨Z1122,Z3881,Z1122,Z1122⟩,⟨Z1834,(R (R Z5122 u14 14) u78 78),Z1834,Z1834⟩,⟨(R u49 Z2496 49),(R Z6504 u28 28),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z3208 u128 128),(R (R Z7637 u24 24) u28 28),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1260 29),(R (R Z4178 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1966,Z5378,Z1966,Z1966⟩,⟨Z2628,Z6735,Z2628,Z2628⟩⟩,⟨⟨Z512,Z3528,Z7770,Z512⟩,⟨Z1443,Z4682,Z1443,Z1443⟩,⟨(R u106 Z2170 106),Z5658,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2764,Z6872,Z2764,Z2764⟩⟩,⟨⟨Z958,Z3726,Z958,Z958⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z4846 u72 72),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u106 Z2279 106),Z6052,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2882,Z7153,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3048,Z7525,(R u1 Z42 1)⟩,⟨Z1143,(R Z4015 u72 72),Z1143,Z1143⟩,⟨Z1853,(R (R Z5142 u14 14) u78 78),Z1853,Z1853⟩,⟨(R u113 Z2517 113),Z6560,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z259,Z3318,(R Z7664 u24 24),Z259⟩,⟨Z1336,Z4280,Z1336,Z1336⟩,⟨(R u39 Z2000 39),Z5410,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2661,(R (R Z6778 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3577,(R (R Z7811 u64 64) u128 128),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1473 29),(R (R (R Z4754 u14 14) u72 72) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2188 106),Z5713,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2783,Z6955,Z2783,Z2783⟩⟩,⟨⟨Z992,Z3769,Z992,Z992⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4891 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2312 45),Z6152,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u113 Z2939 113),(R Z7229 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3086,Z7555,(R u1 Z89 1)⟩,⟨Z1179,(R (R Z4131 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1869,(R (R Z5162 u14 14) u78 78),Z1869,Z1869⟩,⟨(R u113 Z2550 113),Z6616,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u39 Z307 39),Z3370,(R (R (R Z7696 u28 28) u64 64) u128 128),(R u39 Z307 39)⟩,⟨Z1357,Z4460,Z1357,Z1357⟩,⟨Z2042,Z5526,Z2042,Z2042⟩,⟨Z2677,(R Z6820 u24 24),Z2677,Z2677⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3635,(R (R Z7848 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,(R Z4794 u72 72),Z1500,Z1500⟩,⟨Z2223,Z5785,Z2223,Z2223⟩,⟨(R u39 Z2807 39),Z7009,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z1025,Z3823,Z1025,Z1025⟩,⟨(R u106 Z1756 106),(R (R Z5084 u14 14) u78 78),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6356 u24 24),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u106 Z2975 106),Z7314,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u45 (R u29 Z3124 29) 45),(R (R Z7596 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1229,(R (R Z4152 u14 14) u78 78),Z1229,Z1229⟩,⟨Z1943,(R (R Z5191 u14 14) u78 78),Z1943,Z1943⟩,⟨(R u49 Z2587 49),Z6676,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3437,(R (R (R Z7731 u28 28) u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1393,Z4579,Z1393,Z1393⟩,⟨(R (R Z2080 u72 72) u103 103),Z5586,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2742,Z6842,Z2742,Z2742⟩⟩,⟨⟨Z924,Z3679,Z924,Z924⟩,⟨(R u29 Z1557 29),(R Z4817 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2248,Z5980,Z2248,Z2248⟩,⟨Z2843,Z7088,Z2843,Z2843⟩⟩,⟨⟨Z1041,Z3859,Z1041,Z1041⟩,⟨Z1818,(R (R Z5102 u14 14) u78 78),Z1818,Z1818⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z6449 u24 24) u28 28),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3000,Z7354,Z3000,Z3000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3033,(R (R Z7500 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1128,Z3885,Z1128,Z1128⟩,⟨Z1838,(R (R Z5126 u14 14) u78 78),Z1838,Z1838⟩,⟨(R u49 Z2505 49),(R Z6520 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z3232 u64 64),(R Z7644 u24 24),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1287 93),(R (R Z4182 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1971,Z5384,Z1971,Z1971⟩,⟨Z2642,Z6743,Z2642,Z2642⟩⟩,⟨⟨(R u79 Z550 79),Z3538,(R (R Z7781 u64 64) u128 128),(R u79 Z550 79)⟩,⟨Z1450,Z4691,Z1450,Z1450⟩,⟨(R u106 Z2175 106),Z5671,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2771,(R (R Z6877 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z967,Z3737,Z967,Z967⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z4859 u72 72),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R Z2293 u76 76),Z6068,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2889,(R (R Z7172 u64 64) u128 128),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3052,Z7533,(R u65 Z62 65)⟩,⟨Z1147,(R Z4036 u72 72),Z1147,Z1147⟩,⟨Z1857,(R (R Z5146 u14 14) u78 78),Z1857,Z1857⟩,⟨Z2522,Z6572,Z2522,Z2522⟩⟩,⟨⟨Z270,Z3326,(R Z7668 u24 24),Z270⟩,⟨Z1344,Z4311,Z1344,Z1344⟩,⟨Z2030,Z5414,Z2030,Z2030⟩,⟨Z2665,Z6801,Z2665,Z2665⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3591,(R (R Z7822 u64 64) u128 128),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1483 29),(R (R (R Z4758 u14 14) u72 72) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2199,Z5744,Z2199,Z2199⟩,⟨Z2787,(R Z6973 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z3793,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1712,(R Z4901 u72 72),Z1712,Z1712⟩,⟨(R u109 Z2316 109),(R Z6188 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2950,(R Z7240 u28 28),Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3093,(R Z7568 u24 24),(R u1 Z100 1)⟩,⟨Z1186,(R (R Z4136 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u45 Z1879 45),(R (R Z5179 u14 14) u78 78),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2554 113),Z6632,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3382,(R (R (R Z7704 u28 28) u64 64) u128 128),(R u79 Z340 79)⟩,⟨Z1375,Z4491,Z1375,Z1375⟩,⟨Z2046,Z5547,Z2046,Z2046⟩,⟨(R u49 Z2682 49),(R Z6827 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z883,Z3642,Z883,Z883⟩,⟨(R u29 Z1505 29),(R Z4798 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2230,Z5814,Z2230,Z2230⟩,⟨Z2818,(R (R Z7021 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z1029,Z3830,Z1029,Z1029⟩,⟨(R u39 Z1770 39),(R (R Z5088 u14 14) u78 78),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6405 u28 28),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z2983,Z7326,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R u109 (R u93 Z3150 93) 109),Z7606,(R u12 Z150 12)⟩,⟨Z1236,(R (R Z4165 u14 14) u78 78),Z1236,Z1236⟩,⟨Z1948,Z5337,Z1948,Z1948⟩,⟨(R u49 Z2591 49),Z6696,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3491,(R (R Z7740 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1400,Z4588,Z1400,Z1400⟩,⟨(R u45 Z2095 45),Z5607,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2746,Z6849,Z2746,Z2746⟩⟩,⟨⟨Z929,Z3686,Z929,Z929⟩,⟨(R u93 Z1580 93),(R Z4824 u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u12 Z2252 12),Z5996,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7093,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u29 Z1057 29),Z3863,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1822,(R (R Z5106 u14 14) u78 78),Z1822,Z1822⟩,⟨(R Z2457 u16 16),(R Z6464 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3006,(R (R Z7369 u64 64) u128 128),Z3006,Z3006⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41939 ok41939)
