import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s23229 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 1080980470344876076) (lf 26941055131685) (lf 26941055131685)) (node (lf 127557309112518) (lf 1130511270421233712) (lf 127557309112518) (lf 127557309112518)) (lf 16175145191)) (node (node (lf 10537246859) (lf 1008895937332641822) (lf 10537246859) (lf 10537246859)) (node (lf 16308936883) (lf 1080981571198697536) (lf 16308936883) (lf 16308936883)) (node (lf 16174948553) (lf 1130534361642156102) (lf 16174948553) (lf 16174948553)) (lf 141303419314385)) (node (node (lf 3691241495) (lf 918844288233209928) (lf 3691241495) (lf 3691241495)) (node (lf 1564843) (lf 738675560435449868) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1098986069003108360) (lf 1810643) (lf 1810643)) (lf 1711438234393477180)) (node (node (lf 794655) (lf 1080969474154692636) (lf 794655) (lf 794655)) (node (lf 680003) (lf 792718756635082774) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 8560226107782356140102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359023))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 8265060175009817395246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 1130537658700693552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9224444023324234301610)) (node (node (lf 25840603750407) (lf 918841537910636588) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702591025301) (lf 1080987070099095636) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 138004279394392) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7852679221)) (node (node (lf 963870386419851398) (lf 963886881576763476) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094009373) (lf 1130533258238197772) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 134148203937800) (lf 6510321741) (lf 6510321741)) (lf 70927023611969)) (node (node (lf 10773348923200854310916) (lf 7084333437505344225310) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 1130537656955863062) (lf 125908377247941) (lf 125908377247941)) (lf 7315726437) (lf 3473723))) (node (node (node (lf 13221666949) (lf 734173611149213724) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 7896107282434980642868) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681671) (lf 1062950677531951160) (lf 16040681671) (lf 16040681671)) (lf 1067481769849749676)) (node (node (lf 11879440525) (lf 131954482987054) (lf 11879440525) (lf 11879440525)) (node (lf 101717107859607) (lf 137999715434504) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1071986464089030764) (lf 48934106488855) (lf 48934106488855)) (lf 16577880279)) (node (node (lf 729097) (lf 1144037463741677664) (lf 729097) (lf 729097)) (node (lf 4228309023) (lf 137998239465486) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 882787996242837526) (lf 6510338079) (lf 6510338079)) (lf 3449251)) (node (node (lf 12282355879) (lf 8265006123018195828766) (lf 12282355879) (lf 12282355879)) (node (lf 15503909063) (lf 1130531060825522212) (lf 15503909063) (lf 15503909063)) (lf 15906676901) (lf 3342663))) (node (node (node (lf 13355901063) (lf 774706001822973982) (lf 13355901063) (lf 13355901063)) (node (lf 12953460911) (lf 9371954895824997842998) (lf 12953460911) (lf 12953460911)) (node (lf 14027432137) (lf 1130533261996294212) (lf 14027432137) (lf 14027432137)) (lf 17114718443)) (node (node (lf 1946329107) (lf 131954483052598) (lf 1946329107) (lf 1946329107)) (node (lf 1515703) (lf 127553751547912) (lf 1515703) (lf 1515703)) (node (lf 9076798001593970114710) (lf 936838887815544840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17248985273)) (node (node (lf 990878240020267148) (lf 8264925057125391384604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362543153) (lf 1130512368053829652) (lf 4362543153) (lf 4362543153)) (node (lf 70925010280529) (lf 7674728341350577111096) (lf 70925010280529) (lf 70925010280529)) (lf 3178789)) (node (node (lf 15637881009) (lf 1144046257351671838) (lf 15637881009) (lf 15637881009)) (node (lf 44535120437257) (lf 936839992360697894) (lf 44535120437257) (lf 44535120437257)) (lf 16577798375) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 7822230230848925761582) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 1130517867491098672) (lf 13758980235) (lf 13758980235)) (lf 1908965)) (node (node (lf 11610988677) (lf 131951999082526) (lf 11610988677) (lf 11610988677)) (node (lf 1482805) (lf 1144046259633373248) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 114359611883600) (lf 16309199059) (lf 16309199059)) (lf 8892402629997261095088)) (node (node (lf 47832447049751) (lf 131954817695779) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 828747552983023628) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 108857557303304) (lf 1827027) (lf 1827027)) (lf 14093889002893308837950)) (node (node (lf 794689) (lf 7896125283639350624284) (lf 794689) (lf 794689)) (node (lf 1728707) (lf 1130511268676403222) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1108015258624950360) (lf 1876163) (lf 1876163)) (lf 3244337))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 1080987067548958766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 1153018272033013808) (lf 114912724033677) (lf 114912724033677)) (lf 13429720636300764741676)) (node (node (lf 10671480971) (lf 131952939393068) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 138000520839195) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 138004682096728) (lf 134704470319301) (lf 134704470319301)) (lf 16443662517)) (node (node (lf 188425) (lf 1144030862041055299) (lf 188425) (lf 188425)) (node (lf 12953559213) (lf 1130537656284774412) (lf 12953559213) (lf 12953559213)) (node (lf 761933) (lf 675616915825278988) (lf 761933) (lf 761933)) (lf 17249067201)) (node (node (lf 15369347237) (lf 7379508364282998194206) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 792723704772952100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7852630117) (lf 3375425))) (node (node (node (lf 1543577607) (lf 810733699330375708) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715651726) (lf 1080976072835170356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845455) (lf 1130537659237564472) (lf 16040845455) (lf 16040845455)) (lf 69826438291503)) (node (node (lf 11812323468) (lf 1008905283517022260) (lf 11812323468) (lf 11812323468)) (node (lf 135801968320663) (lf 138000520839176) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 1108015261108060268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17114783927)) (node (node (lf 237595) (lf 6641539521041959993372) (lf 237595) (lf 237595)) (node (lf 12953575607) (lf 1071941932995690510) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 1044917583902081046) (lf 15101321431) (lf 15101321431)) (lf 3211529)) (node (node (lf 100617059360903) (lf 1080973872335487006) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 1130534359360454692) (lf 44535120453701) (lf 44535120453701)) (lf 9003074085041038983332) (lf 3457357))) (node (node (node (lf 1006739467) (lf 810737553727979550) (lf 1006739467) (lf 1006739467)) (node (lf 12953460909) (lf 1080973874617188416) (lf 12953460909) (lf 12953460909)) (node (lf 15101206729) (lf 1130538759554515012) (lf 15101206729) (lf 15101206729)) (lf 132507192107241)) (node (node (lf 5704687637) (lf 918839888039215168) (lf 5704687637) (lf 5704687637)) (node (lf 1581241) (lf 130852286480392) (lf 1581241) (lf 1581241)) (node (lf 6510288983) (lf 96762929217544) (lf 6510288983) (lf 6510288983)) (lf 1153056760913526968)) (node (node (lf 1302559) (lf 7527082315773431414812) (lf 1302559) (lf 1302559)) (node (lf 141300197728441) (lf 1044920335634071572) (lf 141300197728441) (lf 141300197728441)) (node (lf 106390194929471084095537232) (lf 8707800052675719594040) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3326245)) (node (node (lf 127555698213028) (lf 7527082324569524437036) (lf 127555698213028) (lf 127555698213028)) (node (lf 57730333810761) (lf 137999850078246) (lf 57730333810761) (lf 57730333810761)) (lf 16040911047) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 1080963977804431406) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710733) (lf 1044931880975925296) (lf 59928551710733) (lf 59928551710733)) (lf 1908937)) (node (node (lf 13758734477) (lf 878297596391964716) (lf 13758734477) (lf 13758734477)) (node (lf 31339638464533) (lf 9371900862525073948744) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 1062963871671484496) (lf 16309182611) (lf 16309182611)) (lf 7986913395)) (node (node (lf 100615985488007) (lf 1144024269602144328) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 891797947766325260) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 1098987168514752520) (lf 1728715) (lf 1728715)) (lf 9445881521099734106334)) (node (node (lf 1351843) (lf 8265096193911231774748) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 1130517865746268182) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1892515) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060943) (lf 8264961099116549947444) (lf 61026184060943) (lf 61026184060943)) (node (lf 8117504253868195217548) (lf 1130512370469748792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057823949)) (node (node (lf 11745353871) (lf 864786796906020910) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424645268) (lf 137998104625160) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 140754333728856) (lf 134704470204565) (lf 134704470204565)) (lf 1103514964915290292)) (node (node (lf 5973155863) (lf 131955757334595) (lf 5973155863) (lf 5973155863)) (node (lf 12684992669) (lf 792718756098211854) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 8707691942095406694412) (lf 15101305037) (lf 15101305037)) (lf 17248821441)) (node (node (lf 8412526040113556504708) (lf 7084369466302363254814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 882795697320525860) (lf 56630687899719) (lf 56630687899719)) (lf 7852564517) (lf 3178821))) (node (node (node (lf 4764852231) (lf 900827138327379996) (lf 4764852231) (lf 4764852231)) (node (lf 167129056133164) (lf 8265006136212335362102) (lf 167129056133164) (lf 167129056133164)) (node (lf 1071978771065159822) (lf 936856485035114564) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16175194347)) (node (node (lf 13960085646) (lf 900819985864613942) (lf 13960085646) (lf 13960085646)) (node (lf 3825655861) (lf 138001863180296) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038389123694614) (lf 1130538762373087342) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9372058511608756486326)) (node (node (lf 1286299) (lf 7895918118056491204636) (lf 1286299) (lf 1286299)) (node (lf 12819292335) (lf 1130493676355878932) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 1153012772662607910) (lf 1827031) (lf 1827031)) (lf 3195149)) (node (node (lf 12416508069) (lf 1080976071358775326) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852103) (lf 1153011673150554139) (lf 48933703852103) (lf 48933703852103)) (lf 7047274567) (lf 3293521))) (node (node (node (lf 11476787339) (lf 864780749256523806) (lf 11476787339) (lf 11476787339)) (node (lf 16174817457) (lf 8265060184905422045248) (lf 16174817457) (lf 16174817457)) (node (lf 1843409) (lf 108857557303323) (lf 1843409) (lf 1843409)) (lf 132507192074449)) (node (node (lf 99516339626117) (lf 1008911880586788928) (lf 99516339626117) (lf 99516339626117)) (node (lf 417819) (lf 135250333057032) (lf 417819) (lf 417819)) (node (lf 5973385289) (lf 101160975794184) (lf 5973385289) (lf 5973385289)) (lf 140753864818872)) (node (node (lf 999886538786652302) (lf 7527091322972686172188) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 1130534358286712852) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 8560181070686570725444) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260711)) (node (node (lf 7181017131) (lf 8265006130714777223212) (lf 7181017131) (lf 7181017131)) (node (lf 114912455614661) (lf 1130533259983028262) (lf 114912455614661) (lf 114912455614661)) (lf 15503777959) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 130304007577765) (lf 8265006131814288850990) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 1071953478740197424) (lf 59928551661581) (lf 59928551661581)) (lf 16040960235)) (node (node (lf 112711552966797) (lf 878307491996762156) (lf 112711552966797) (lf 112711552966797)) (node (lf 93089501971846011145191444) (lf 1080987069562224716) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 1130537660848177232) (lf 48933972254741) (lf 48933972254741)) (lf 16577880275)) (node (node (lf 819742003734659206) (lf 131955086876748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575917) (lf 85221547114508) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 1044949469739221000) (lf 1663131) (lf 1663131)) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 7084324430306089467934) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 1130531059885998102) (lf 117111747322053) (lf 117111747322053)) (lf 1990851) (lf 3522871))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 1080969475765305396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 101165472350264) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1080994218402152652)) (node (node (lf 11745222795) (lf 918841538044854318) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 137998641561608) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 1130534363923857512) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 69826975162423)) (node (node (lf 3825377289) (lf 131956428505155) (lf 3825377289) (lf 3825377289)) (node (lf 4362592303) (lf 1130512367651176462) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 9445795893325266255886) (lf 14832738461) (lf 14832738461)) (lf 3195139)) (node (node (lf 10846928735012479320070) (lf 7379562407478526738462) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736542807803314182) (lf 90165859352603) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15638241477) (lf 3342661))) (node (node (node (lf 10134610055) (lf 131951864864796) (lf 10134610055) (lf 10134610055)) (node (lf 106114751783085) (lf 1080973873946099766) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 138001863344196) (lf 53331750395977) (lf 53331750395977)) (lf 132507192058031)) (node (node (lf 14161191059) (lf 1008906378532118582) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 138002668584968) (lf 106115288719541) (lf 106115288719541)) (node (lf 999917328870719638) (lf 882787994900283400) (lf 999917328870719638) (lf 999917328870719638)) (lf 17249001705)) (node (node (lf 1946329101) (lf 7084324429206577840156) (lf 1946329101) (lf 1946329101)) (node (lf 17114325167) (lf 828747553519894548) (lf 17114325167) (lf 17114325167)) (node (lf 1826975) (lf 8707691961886615994416) (lf 1826975) (lf 1826975)) (lf 3391773)) (node (node (lf 15637880999) (lf 8265105202209998159902) (lf 15637880999) (lf 15637880999)) (node (lf 48933166964745) (lf 882796796832153638) (lf 48933166964745) (lf 48933166964745)) (lf 7986798663) (lf 3490133))) (node (node (node (lf 42333143932939) (lf 918821190502998046) (lf 42333143932939) (lf 42333143932939)) (node (lf 3557187603) (lf 8265096213702441074752) (lf 3557187603) (lf 3557187603)) (node (lf 15101206733) (lf 1130531063107223622) (lf 15101206733) (lf 15101206733)) (lf 132507057856721)) (node (node (lf 954848892909928580) (lf 131954483134528) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548459) (lf 639588114712608780) (lf 1548459) (lf 1548459)) (node (lf 679963) (lf 107758045659144) (lf 679963) (lf 679963)) (lf 8658002029)) (node (node (lf 253981) (lf 7527136358968959959068) (lf 253981) (lf 253981)) (node (lf 1597507) (lf 738675561106538518) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 1044942872669519940) (lf 876645) (lf 876645)) (lf 3391789)) (node (node (lf 15772016811) (lf 1080973873275011116) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747652) (lf 1130538757541249062) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1621353597059760200) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3211625) (lf 286725) (lf 286725)) (node (lf 59926403964965) (lf 1080981569856520236) (lf 59926403964965) (lf 59926403964965)) (node (lf 127557309112516) (lf 891809493645049904) (lf 127557309112516) (lf 127557309112516)) (lf 1908967)) (node (node (lf 11610988683) (lf 1008893184392585246) (lf 11610988683) (lf 11610988683)) (node (lf 12282388627) (lf 9371909865326282195008) (lf 12282388627) (lf 12282388627)) (node (lf 16175079633) (lf 1130537660177088582) (lf 16175079633) (lf 16175079633)) (lf 141303419314353)) (node (node (lf 5838725143) (lf 954873085252239432) (lf 5838725143) (lf 5838725143)) (node (lf 1564827) (lf 1130493675819008012) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 1107993268392067080) (lf 1810635) (lf 1810635)) (lf 1711431637323710524)) (node (node (lf 6510092319) (lf 9371810766343270563868) (lf 6510092319) (lf 6510092319)) (node (lf 1614019) (lf 1130500273559961622) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1044943972181147718) (lf 1892581) (lf 1892581)) (lf 3457327))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 1080976072432517166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939107644646129676) (lf 1107982275759226928) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1941613)) (node (node (lf 9961448981879698046982) (lf 963864884029186092) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103915996881045) (lf 9371954912317672259668) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 129752774836312) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852564533)) (node (node (lf 7896026205551422750854) (lf 1008922871206674499) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499757) (lf 1071941932861472780) (lf 499757) (lf 499757)) (node (lf 794717) (lf 135247849783304) (lf 794717) (lf 794717)) (lf 8657838145)) (node (node (lf 10773348927598900822020) (lf 8264925058224903012382) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 1130538756467507222) (lf 117111747289221) (lf 117111747289221)) (lf 7852597349) (lf 3506491))) (node (node (node (lf 13221798021) (lf 711654507528044572) (lf 13221798021) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 8265042163909842763828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13624729743) (lf 1130533261190987832) (lf 13624729743) (lf 13624729743)) (lf 1080994217999302828)) (node (node (lf 14026924173) (lf 819754099167117364) (lf 14026924173) (lf 14026924173)) (node (lf 135802102669479) (lf 91269867290632) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 1130534364192292972) (lf 65426915254295) (lf 65426915254295)) (lf 16577880247)) (node (node (lf 729145) (lf 139654084190334) (lf 729145) (lf 729145)) (node (lf 8523341879) (lf 1044920335231418382) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 891795195497594902) (lf 8523604055) (lf 8523604055)) (lf 3514795)) (node (node (lf 11745419399) (lf 1080969474288910366) (lf 11745419399) (lf 11745419399)) (node (lf 14430036103) (lf 1062939682415673380) (lf 14430036103) (lf 14430036103)) (lf 16443547845) (lf 3375437))) (node (node (node (lf 13356032135) (lf 878296495940796446) (lf 13356032135) (lf 13356032135)) (node (lf 16174686383) (lf 1144046258962284598) (lf 16174686383) (lf 16174686383)) (node (lf 15101206733) (lf 1071964473856475204) (lf 15101206733) (lf 15101206733)) (lf 16040943791)) (node (node (lf 46731190509587) (lf 900825489529700416) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526453) (lf 138004279394312) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348821) (lf 90165859352584) (lf 53332287348821) (lf 53332287348821)) (lf 16443580601)) (node (node (lf 990895282651873428) (lf 1080959578549895196) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 70922862534705) (lf 936833944576983060) (lf 70922862534705) (lf 70922862534705)) (node (lf 6510288977) (lf 882806687940509752) (lf 6510288977) (lf 6510288977)) (lf 3195173)) (node (node (lf 101166882275492) (lf 7527055302971760164908) (lf 101166882275492) (lf 101166882275492)) (node (lf 57730333745221) (lf 1130517866820010022) (lf 57730333745221) (lf 57730333745221)) (lf 15638257863) (lf 3539287)))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 1080962878292787246) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925323) (lf 96762929217563) (lf 1925323) (lf 1925323)) (lf 16175145161)) (node (node (lf 13758472325) (lf 1144003926154002462) (lf 13758472325) (lf 13758472325)) (node (lf 31339638579237) (lf 7822338331533634011208) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916691) (lf 138002668650576) (lf 14295916691) (lf 14295916691)) (lf 9445818464107209818288)) (node (node (lf 100615985488019) (lf 131954817695811) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056371) (lf 1130504670935449612) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 1044943972181000200) (lf 1827019) (lf 1827019)) (lf 14093889002892771967038)) (node (node (lf 1335331) (lf 8265060165114212745244) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 891797948437413910) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1153052355081388120) (lf 1876131) (lf 1876131)) (lf 3375413))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 9371954891426951331886) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 882806692436803640) (lf 130306155323533) (lf 130306155323533)) (lf 132507057873101)) (node (node (lf 1171595) (lf 131952938606636) (lf 1171595) (lf 1171595)) (node (lf 9002857885867424759956) (lf 16845045787) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 138005084799064) (lf 117112149942421) (lf 117112149942421)) (lf 16443547861)) (node (node (lf 729111) (lf 1008923970718318659) (lf 729111) (lf 729111)) (node (lf 12953559197) (lf 1107970729880502284) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 6789194529629104635916) (lf 6241755165) (lf 6241755165)) (lf 141304358904001)) (node (node (lf 12148056197) (lf 7527082316872943042590) (lf 12148056197) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 1130500274499485732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315693637) (lf 3408193))) (node (node (node (lf 2617319431) (lf 819740898585133084) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715618958) (lf 1080987067951611956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159878) (lf 1130538758749208632) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 13503584176538450182190)) (node (node (lf 13959807116) (lf 1008905279020490804) (lf 13959807116) (lf 13959807116)) (node (lf 7010591510958326464662) (lf 101165472088072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 1153051255569743899) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16577781975)) (node (node (lf 253979) (lf 6715326497336932417564) (lf 253979) (lf 253979)) (node (lf 12953575599) (lf 1130534357884059662) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 1153003976569585686) (lf 1843423) (lf 1843423)) (lf 3227913)) (node (node (lf 127005875364007) (lf 7822338308443889827870) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 1098968479434702884) (lf 48933166964805) (lf 48933166964805)) (lf 1892455) (lf 3490125))) (node (node (node (lf 9597722763) (lf 810734798842003486) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607917) (lf 9371846814931498893376) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948553) (lf 1153059506470518852) (lf 16174948553) (lf 16174948553)) (lf 141303419363565)) (node (node (lf 46732801187861) (lf 918839882200670272) (lf 46732801187861) (lf 46732801187861)) (node (lf 516157) (lf 138004682096648) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 1062946276330831880) (lf 5973401673) (lf 5973401673)) (lf 140753999134904)) (node (node (lf 86441664369572064459407374) (lf 8264952078723155656732) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197695665) (lf 1062934734143586324) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 1153022668267257912) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162407)) (node (node (lf 127555698294950) (lf 1080962878158569516) (lf 127555698294950) (lf 127555698294950)) (node (lf 48933703852041) (lf 1044926383417786406) (lf 48933703852041) (lf 48933703852041)) (lf 16040911015) (lf 3473755)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 7527136368864564609070) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 1130531061630828592) (lf 59928820162629) (lf 59928820162629)) (lf 7449976939)) (node (node (lf 95118293049477) (lf 810742501865848876) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 8265105225299742343240) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 1130533262801600592) (lf 1744981) (lf 1744981)) (lf 16577896691)) (node (node (lf 118208171532423) (lf 954875276826345539) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 1130512367516958732) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 1107994367903711240) (lf 2056403) (lf 2056403)) (lf 9445881521099734106302)) (node (node (lf 1368227) (lf 1080987066340999196) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 85222218203158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1990891) (lf 3408183))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 7379562419573154644020) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707800064226900869260) (lf 936849887965347896) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507057823917)) (node (node (lf 1302671) (lf 864786790463569966) (lf 1302671) (lf 1302671)) (node (lf 1499191) (lf 85221680726024) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 1062977065811017832) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2023543)) (node (node (lf 172041) (lf 131955758227542) (lf 172041) (lf 172041)) (node (lf 864795044384964764) (lf 882790748645785614) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101304989) (lf 882782498684698636) (lf 15101304989) (lf 15101304989)) (lf 1157564758318907584)) (node (node (lf 1368103) (lf 7527091324072197799966) (lf 1368103) (lf 1368103)) (node (lf 47833655336967) (lf 1130511269615927332) (lf 47833655336967) (lf 47833655336967)) (lf 6778560549) (lf 3195205))) (node (node (node (lf 2617434119) (lf 1008895937198424092) (lf 2617434119) (lf 2617434119)) (node (lf 167130062790702) (lf 1080969475899523126) (lf 167130062790702) (lf 167130062790702)) (node (lf 1071978771065127054) (lf 1130517868833275972) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 132507192090799)) (node (node (lf 13960085644) (lf 900827140072210486) (lf 13960085644) (lf 13960085644)) (node (lf 4362543159) (lf 108862053597192) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 828743699054886920) (lf 118211661586583) (lf 118211661586583)) (lf 17249001717)) (node (node (lf 1302683) (lf 8264852999531353325596) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 747682760227078164) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 9445795906519405789222) (lf 17114587351) (lf 17114587351)) (lf 3244301)) (node (node (lf 15637733541) (lf 9371864810638310735902) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874311) (lf 792724797103849499) (lf 57729796874311) (lf 57729796874311)) (lf 7047274535) (lf 3375445))) (node (node (node (lf 13624270987) (lf 864777994370547742) (lf 13624270987) (lf 13624270987)) (node (lf 1974449) (lf 1080976073640476736) (lf 1974449) (lf 1974449)) (node (lf 1974481) (lf 108862053744710) (lf 1974481) (lf 1974481)) (lf 141303419363537)) (node (node (lf 117108525670533) (lf 1008911876090257472) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584834534455200006170) (lf 138005219033096) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510288969) (lf 1153022668266995720) (lf 6510288969) (lf 6510288969)) (lf 2089211)) (node (node (lf 999903581552459926) (lf 8264961085922410414108) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151792) (lf 1098963531162615828) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589668560) (lf 9445624786226239815748) (lf 140752589668560) (lf 140752589668560)) (lf 3309863)) (node (node (lf 11745468587) (lf 1080969475228434476) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 1071947981182058534) (lf 128106595147973) (lf 128106595147973)) (lf 9076870068535266164902) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3277175) (lf 1204363) (lf 1204363)) (node (lf 103915728511117) (lf 1080969475362652206) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 1130534360165761072) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906726059)) (node (node (lf 7527046286980775231620) (lf 900814494413422636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593337364) (lf 9371954907919625748556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045637) (lf 1130538760359821392) (lf 64327672045637) (lf 64327672045637)) (lf 16577880243)) (node (node (lf 963857191810515078) (lf 131955087138892) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 532541) (lf 1044920335097200652) (lf 532541) (lf 532541)) (node (lf 9224371956932425629850) (lf 127550328864776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2105473)) (node (node (lf 29140078338053) (lf 7527046288075924013086) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840344261) (lf 1062934734277804054) (lf 125907840344261) (lf 125907840344261)) (lf 1990819) (lf 3277113))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221927) (lf 9371810779537410097204) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730823) (lf 138001058037816) (lf 16040730823) (lf 16040730823)) (lf 1080994218402152620)) (node (node (lf 10671480967) (lf 1008901984982138926) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508519) (lf 85222217662472) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653250196) (lf 1099005862830047336) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 69826975031351)) (node (node (lf 5972860937) (lf 131956429316192) (lf 5972860937) (lf 5972860937)) (node (lf 4362592287) (lf 936833944174329870) (lf 4362592287) (lf 4362592287)) (node (lf 1008927826794610844) (lf 828743701202665492) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3219847)) (node (node (lf 10847144912193109418018) (lf 7527136360068471586846) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 90170356072484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638241445) (lf 3162439))) (node (node (node (lf 11208351879) (lf 131954482839580) (lf 11208351879) (lf 11208351879)) (node (lf 12953460911) (lf 8265105215404137693238) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791060552) (lf 1044942876092203076) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 17114734831)) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 5905801224) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951382) (lf 891795194289242120) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249001657)) (node (node (lf 85837127663780156267462668) (lf 7527046286976412385308) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325151) (lf 1130504671472320532) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 9445561724836340236336) (lf 17114587295) (lf 17114587295)) (lf 3490077)) (node (node (lf 12416589989) (lf 1080981568916996126) (lf 12416589989) (lf 12416589989)) (node (lf 57729259986953) (lf 1130511269750145062) (lf 57729259986953) (lf 57729259986953)) (lf 7986798631) (lf 3359063))) (node (node (node (lf 42334217805837) (lf 954849988058832926) (lf 42334217805837) (lf 42334217805837)) (node (lf 7717953587) (lf 1080980471687053376) (lf 7717953587) (lf 7717953587)) (node (lf 16174948557) (lf 1062958374113345606) (lf 16174948557) (lf 16174948557)) (lf 141303419347153)) (node (node (lf 954862087049461892) (lf 1144019869408149568) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 698136016963354636) (lf 1548443) (lf 1548443)) (node (lf 614427) (lf 1044942872669356040) (lf 614427) (lf 614427)) (lf 7852630077)) (node (node (lf 4362330141) (lf 7822284264148849655836) (lf 4362330141) (lf 4362330141)) (node (lf 565315) (lf 1130493676490096662) (lf 565315) (lf 565315)) (node (lf 942181) (lf 1153029265337024580) (lf 942181) (lf 942181)) (lf 3457325)) (node (node (lf 15771984011) (lf 7822338316140471222316) (lf 15771984011) (lf 15771984011)) (node (lf 114362699792580) (lf 1153012772662198299) (lf 114362699792580) (lf 114362699792580)) (lf 1621353597059760200) (lf 3162467))))) (node (node (node (node (node (lf 90119) (lf 3228009) (lf 90119) (lf 90119)) (node (lf 33538393350181) (lf 1080987067414741036) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679563) (lf 1130512369932877872) (lf 1679563) (lf 1679563)) (lf 16175145189)) (node (node (lf 13758472331) (lf 1008913529518686238) (lf 13758472331) (lf 13758472331)) (node (lf 16308953267) (lf 1080987068756918336) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 1130538759688732742) (lf 5839167571) (lf 5839167571)) (lf 141303419117745)) (node (node (lf 5838921751) (lf 963880277192015939) (lf 5838921751) (lf 5838921751)) (node (lf 2056383) (lf 747682759690207244) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 1153029265336860680) (lf 2056413) (lf 2056413)) (lf 2089087)) (node (node (lf 532509) (lf 7527172387765978988572) (lf 532509) (lf 532509)) (node (lf 1630403) (lf 1130504671606538262) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1153030364848652358) (lf 1925349) (lf 1925349)) (lf 3178801))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 9371864819434403758126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 1130538758212337712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7315742765)) (node (node (lf 1215997189164187654) (lf 1008900885470511148) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702322458773) (lf 1080987070233313366) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 138004547862616) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7852433461)) (node (node (lf 188437) (lf 131955623747668) (lf 188437) (lf 188437)) (node (lf 499741) (lf 1130534357749841932) (lf 499741) (lf 499741)) (node (lf 6241820749) (lf 140746079010824) (lf 6241820749) (lf 6241820749)) (lf 17249067249)) (node (node (lf 12148121765) (lf 1080959578684112926) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172896167502018) (lf 747687708499165220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047258181) (lf 3522875))) (node (node (node (lf 1105927) (lf 878296495806578716) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 1080973873811882036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966907023) (lf 1071957876786708536) (lf 14966907023) (lf 14966907023)) (lf 1957999)) (node (node (lf 14027202703) (lf 864790088998453300) (lf 14027202703) (lf 14027202703)) (node (lf 135802102669463) (lf 137999849668616) (lf 135802102669463) (lf 135802102669463)) (node (lf 65427317907527) (lf 1099008061853302892) (lf 65427317907527) (lf 65427317907527)) (lf 17114783975)) (node (node (lf 5973155849) (lf 139654083887171) (lf 5973155849) (lf 5973155849)) (node (lf 8523341871) (lf 1130531059349127182) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 936831191771381782) (lf 6376054815) (lf 6376054815)) (lf 3547567)) (node (node (lf 15503646887) (lf 9371810767442782191646) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 1130533259848810532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443547813) (lf 3391821))) (node (node (node (lf 4899020807) (lf 783715955963707422) (lf 4899020807) (lf 4899020807)) (node (lf 1450157) (lf 7822320312737077985344) (lf 1450157) (lf 1450157)) (node (lf 16174948557) (lf 1130534361507938372) (lf 16174948557) (lf 16174948557)) (lf 17114718439)) (node (node (lf 3557007381) (lf 900825483422752832) (lf 3557007381) (lf 3557007381)) (node (lf 12953526453) (lf 129752774836232) (lf 12953526453) (lf 12953526453)) (node (lf 5973401685) (lf 891803990382395400) (lf 5973401685) (lf 5973401685)) (lf 17248886969)) (node (node (lf 990895282651873420) (lf 9371729701549977747484) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8657575985) (lf 85222083985428) (lf 8657575985) (lf 8657575985)) (node (lf 8657838169) (lf 8707746009480191049784) (lf 8657838169) (lf 8657838169)) (lf 3227941)) (node (node (lf 1044936280432230564) (lf 1080959579623637036) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 48933166948361) (lf 91265370996763) (lf 48933166948361) (lf 48933166948361)) (lf 15638257831) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 7379517380278345973806) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 96767425839152) (lf 1663115) (lf 1663115)) (lf 1974505)) (node (node (lf 11611119757) (lf 1144001175226966046) (lf 11611119757) (lf 11611119757)) (node (lf 29140480991253) (lf 1080976074177347656) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 1044949473161969744) (lf 16309215443) (lf 16309215443)) (lf 9445818464106941382832)) (node (node (lf 118208171532435) (lf 131954818703432) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 882790748511567884) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 1062958370958917640) (lf 2056415) (lf 2056415)) (lf 14093884494345342271550)) (node (node (lf 303139) (lf 1080976071224557596) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 1130512368188047382) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 9445804952201567518828) (lf 1925351) (lf 1925351)) (lf 3424565))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 26941189316623) (lf 1144046258425413678) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 1130511270958104632) (lf 130305886822541) (lf 130305886822541)) (lf 132507057873069)) (node (node (lf 10671480967) (lf 131954482970668) (lf 10671480967) (lf 10671480967)) (node (lf 9002839869819446395028) (lf 138004279394331) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 138005219033176) (lf 134705007206597) (lf 134705007206597)) (lf 16443547829)) (node (node (lf 3825393673) (lf 1008923977362178134) (lf 3825393673) (lf 3825393673)) (node (lf 12685058221) (lf 738675560569667598) (lf 12685058221) (lf 12685058221)) (node (lf 761885) (lf 7231952416195958210572) (lf 761885) (lf 761885)) (lf 17248952545)) (node (node (lf 15369412773) (lf 8264952079822667284510) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 828752501791981604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315693605) (lf 3522881))) (node (node (node (lf 4764803079) (lf 864780749122306076) (lf 4764803079) (lf 4764803079)) (node (lf 1450033) (lf 7379562420672666271798) (lf 1450033) (lf 1450033)) (node (lf 999913480043151502) (lf 891820488761327684) (lf 999913480043151502) (lf 999913480043151502)) (lf 1648378493627318318)) (node (node (lf 114361021612172) (lf 131953476263988) (lf 114361021612172) (lf 114361021612172)) (node (lf 9076653869361651925158) (lf 138001057775624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1130537662861443182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577781943)) (node (node (lf 221203) (lf 7084261378811794538524) (lf 221203) (lf 221203)) (node (lf 12953575583) (lf 698140415546802196) (lf 12953575583) (lf 12953575583)) (node (lf 17114603743) (lf 9445777883324803252246) (lf 17114603743) (lf 17114603743)) (lf 3293449)) (node (node (lf 8486322024707295297670) (lf 7896125284738862252062) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1130537657895387172) (lf 57729259987013) (lf 57729259987013)) (lf 7449944167) (lf 3539277))) (node (node (node (lf 11476770955) (lf 819744752982736926) (lf 11476770955) (lf 11476770955)) (node (lf 16174686381) (lf 7822338327135587500096) (lf 16174686381) (lf 16174686381)) (node (lf 1712329) (lf 936857584546742342) (lf 1712329) (lf 1712329)) (lf 132507192107217)) (node (node (lf 99516339626131) (lf 954868679756505152) (lf 99516339626131) (lf 99516339626131)) (node (lf 499739) (lf 134150821412872) (lf 499739) (lf 499739)) (node (lf 53332287332425) (lf 882806686598234120) (lf 53332287332425) (lf 53332287332425)) (lf 135256306679992)) (node (node (lf 105014031999119) (lf 1080962877084827676) (lf 105014031999119) (lf 105014031999119)) (node (lf 869299194305118384) (lf 1130533258775068692) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958095056) (lf 7674737355146901635140) (lf 123709958095056) (lf 123709958095056)) (lf 3211559)) (node (node (lf 127555698294948) (lf 1080963977670213676) (lf 127555698294948) (lf 127555698294948)) (node (lf 57729796874249) (lf 1130531060959739942) (lf 57729796874249) (lf 57729796874249)) (lf 16577781959) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 7822284274044454305838) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1062946279485440048) (lf 44535388872717) (lf 44535388872717)) (lf 7315742795)) (node (node (lf 112710479093893) (lf 864785697394393132) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864341) (lf 1080987069293789256) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 1071971070926241872) (lf 64327135158341) (lf 64327135158341)) (lf 16443662547)) (node (node (lf 118209782210711) (lf 963882476215304259) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 936833944040112140) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 1153030364848504840) (lf 1728667) (lf 1728667)) (lf 9445881521099733975230)) (node (node (lf 1400995) (lf 9371954881531346681884) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 137998776336406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1925315) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 34637770711055) (lf 7527136372163099492404) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 1130517868027969592) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057627309)) (node (node (lf 1433743) (lf 900815593925050414) (lf 1433743) (lf 1433743)) (node (lf 31339772796951) (lf 137998238859272) (lf 31339772796951) (lf 31339772796951)) (node (lf 990909030104334484) (lf 1130533264412213352) (lf 990909030104334484) (lf 990909030104334484)) (lf 69826975260759)) (node (node (lf 466965) (lf 1144031961552699459) (lf 466965) (lf 466965)) (node (lf 1564735) (lf 1130511268139532302) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1152998479011446796) (lf 14832804045) (lf 14832804045)) (lf 3162371)) (node (node (lf 30239724199943) (lf 8264961087021922041886) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736550504451858498) (lf 891802896575283236) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 15906709733) (lf 3227973))) (node (node (node (lf 4764917767) (lf 1008892084880957468) (lf 4764917767) (lf 4764917767)) (node (lf 167130062790700) (lf 9371810780636921724982) (lf 167130062790700) (lf 167130062790700)) (node (lf 1071978770662473870) (lf 107758045659163) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 140203907735783)) (node (node (lf 1543675923) (lf 954863182198366262) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 138001997414408) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 81369766199304) (lf 135804116066455) (lf 135804116066455)) (lf 16577896681)) (node (node (lf 1269907) (lf 1080950782456741916) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 792718756500865044) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 7231952435987167510576) (lf 14967038111) (lf 14967038111)) (lf 3162383)) (node (node (lf 12416589991) (lf 8265096195010743402526) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453641) (lf 792724804284579878) (lf 44535120453641) (lf 44535120453641)) (lf 7449927751) (lf 3391829))) (node (node (node (lf 7453250302387237781643) (lf 900806791725080606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174817457) (lf 9371864829330008408128) (lf 16174817457) (lf 16174817457)) (node (lf 132505178579145) (lf 138001997561926) (lf 132505178579145) (lf 132505178579145)) (lf 141303419363505)) (node (node (lf 117110136348821) (lf 131954281570368) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564861) (lf 140747891277832) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 891820483057057800) (lf 761931) (lf 761931)) (lf 2056435)) (node (node (lf 999903581552459918) (lf 1080963976596471836) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231119024) (lf 1130537656821645332) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589652176) (lf 936856480538820676) (lf 140752589652176) (lf 140752589652176)) (lf 3326247)) (node (node (lf 11611234443) (lf 9371810775139363586092) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 1098969578946330662) (lf 128107132035271) (lf 128107132035271)) (lf 1908841) (lf 3440993)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 9371810776238875213870) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 1098975073886666779) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943819)) (node (node (lf 1171471) (lf 900827139401121836) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 1144046260438679628) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 127550328864795) (lf 64327135043605) (lf 64327135043605)) (lf 9224480056519836713138)) (node (node (lf 963870386419851410) (lf 1144026463994478659) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074925) (lf 1130531059214909452) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 129749620555784) (lf 1810525) (lf 1810525)) (lf 8658083937)) (node (node (lf 55528894341157) (lf 8264916051025648255006) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 1130533258909286422) (lf 112713432342661) (lf 112713432342661)) (lf 8929278100447367282850) (lf 3359035))) (node (node (node (lf 13221601413) (lf 107214463729699) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971407) (lf 7527172400960118521908) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027382927) (lf 1044936279022436408) (lf 14027382927) (lf 14027382927)) (lf 8855504637150434525356)) (node (node (lf 11745222791) (lf 1008901980485607470) (lf 11745222791) (lf 11745222791)) (node (lf 65424633159703) (lf 137998775795720) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 1130537662458789992) (lf 1761367) (lf 1761367)) (lf 13798700558169410289718)) (node (node (lf 5973155861) (lf 1144037461594194016) (lf 5973155861) (lf 5973155861)) (node (lf 8523358271) (lf 1130517865209397262) (lf 8523358271) (lf 8523358271)) (node (lf 6510338135) (lf 7305658333195195957270) (lf 6510338135) (lf 6510338135)) (lf 3293443)) (node (node (lf 10847144907794593103878) (lf 7822284265248361283614) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430052551) (lf 137999715860516) (lf 14430052551) (lf 14430052551)) (lf 16443613413) (lf 3227975))) (node (node (node (lf 13355835527) (lf 1144000075715338268) (lf 13355835527) (lf 13355835527)) (node (lf 1450159) (lf 1080981570527608886) (lf 1450159) (lf 1450159)) (node (lf 184723389907016) (lf 1130531062973005892) (lf 184723389907016) (lf 184723389907016)) (lf 140203907735727)) (node (node (lf 7748434236364146507923) (lf 131953610481718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 10402594824) (lf 12953526455) (lf 12953526455)) (node (lf 1108003719927611542) (lf 82469277843464) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16577798329)) (node (node (lf 103914386137229) (lf 8264916049926136627228) (lf 103914386137229) (lf 103914386137229)) (node (lf 9371810785588483047582) (lf 882790749048438804) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1843297) (lf 1062946276331159600) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 15637815461) (lf 1080987066475216926) (lf 15637815461) (lf 15637815461)) (node (lf 48933703852101) (lf 891803996086911014) (lf 48933703852101) (lf 48933703852101)) (lf 6912794663) (lf 3408215))) (node (node (node (lf 9887652997285959254020) (lf 963857187447791646) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12282405043) (lf 9371900858127027437632) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353737) (lf 1130533262130511942) (lf 132506252353737) (lf 132506252353737)) (lf 141303419347121)) (node (node (lf 7822230220957683957892) (lf 1144019866924638272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056381) (lf 698139315498287116) (lf 2056381) (lf 2056381)) (node (lf 12765570287955020955674) (lf 1062957271447273480) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 1711438234930479164)) (node (node (lf 6509813789) (lf 7896071240443822080028) (lf 6509813789) (lf 6509813789)) (node (lf 581699) (lf 747682760361295894) (lf 581699) (lf 581699)) (node (lf 876647) (lf 9003074065242245660740) (lf 876647) (lf 876647)) (lf 3506477)) (node (node (lf 8633859947400709554314) (lf 8265060173910305767468) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249747652) (lf 828759098861748272) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 197919140266056) (lf 3195235))))) (node (node (node (node (node (lf 548871) (lf 3309929) (lf 548871) (lf 548871)) (node (lf 26941055082509) (lf 1144046258291195948) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 936845489918836784) (lf 15772262603) (lf 15772262603)) (lf 16175145189)) (node (node (lf 10537246853) (lf 131952335372318) (lf 10537246853) (lf 10537246853)) (node (lf 8929043885775664726162) (lf 9371954901322555981888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 1153059506604736582) (lf 14430150867) (lf 14430150867)) (lf 9445818464107210014928)) (node (node (lf 30238650327059) (lf 963880284506996808) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466539) (lf 792718755963994124) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 936857579513495560) (lf 1810587) (lf 1810587)) (lf 70927023792239)) (node (node (lf 794653) (lf 1080973872201269276) (lf 794653) (lf 794653)) (node (lf 1663171) (lf 882790749182656534) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1044949469739286608) (lf 1990885) (lf 1990885)) (lf 3211569))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 1080980470479093806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 1153018270220419099) (lf 130306155323589) (lf 130306155323589)) (lf 7315497005)) (node (node (lf 1215997190170861574) (lf 1008900880973979692) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 6936804533563976614036) (lf 1144046261780856928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 130852286480472) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16443662549)) (node (node (lf 1543675913) (lf 131955624009812) (lf 1543675913) (lf 1543675913)) (node (lf 12953559221) (lf 1098963530625744908) (lf 12953559221) (lf 12953559221)) (node (lf 761941) (lf 1108015258624950280) (lf 761941) (lf 761941)) (lf 17249067233)) (node (node (lf 11611185285) (lf 7084360459103108497438) (lf 11611185285) (lf 11611185285)) (node (lf 7822338331541218279556) (lf 792723697592205339) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7047258149) (lf 3350935))) (node (node (node (lf 1006706695) (lf 878297595318222876) (lf 1006706695) (lf 1006706695)) (node (lf 8781442908838841073806) (lf 9371846808334429126708) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040648847) (lf 1130534360702631992) (lf 16040648847) (lf 16040648847)) (lf 69826438324271)) (node (node (lf 14027202701) (lf 900827139937992756) (lf 14027202701) (lf 14027202701)) (node (lf 105015642742935) (lf 96767425511432) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 1130537662727225452) (lf 65426780905495) (lf 65426780905495)) (lf 17114783959)) (node (node (lf 1269787) (lf 139654084452478) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 1062934733740933134) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 9445669796933746163734) (lf 8523603999) (lf 8523603999)) (lf 3178761)) (node (node (lf 15503515783) (lf 8265042151815214858270) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 1071946881670430756) (lf 1646665) (lf 1646665)) (lf 15369543845) (lf 3440973))) (node (node (node (lf 1188989884648439812) (lf 783713201077731358) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16174686381) (lf 8265042170506912530496) (lf 16174686381) (lf 16174686381)) (node (lf 1712333) (lf 1130537660042870852) (lf 1712333) (lf 1712333)) (lf 9372026984762366017710)) (node (node (lf 5704491029) (lf 900827140743299136) (lf 5704491029) (lf 5704491029)) (node (lf 1515701) (lf 138004547862536) (lf 1515701) (lf 1515701)) (node (lf 53332287348809) (lf 91265370996744) (lf 53332287348809) (lf 53332287348809)) (lf 140753999134952)) (node (node (lf 8117414155484147122316) (lf 7084360458003596869660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241712) (lf 137998642118676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8657838161) (lf 891813887195267128) (lf 8657838161) (lf 8657838161)) (lf 3309861)) (node (node (lf 127555161342116) (lf 7379508371979579588652) (lf 127555161342116) (lf 127555161342116)) (node (lf 57729259970569) (lf 91269867700262) (lf 57729259970569) (lf 57729259970569)) (lf 16577847527) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 8264961095818015064110) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 138000521166896) (lf 1679437) (lf 1679437)) (lf 16175145161)) (node (node (lf 13758603405) (lf 783720904101576748) (lf 13758603405) (lf 13758603405)) (node (lf 64324987412517) (lf 1080980472223924296) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 1130531063778312272) (lf 14430134419) (lf 14430134419)) (lf 9445818463007429755056)) (node (node (lf 118209782145171) (lf 1144024264971190339) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 891789696731144204) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 1071965570347876360) (lf 1826971) (lf 1826971)) (lf 141304358953199)) (node (node (lf 319523) (lf 9371864809538799108124) (lf 319523) (lf 319523)) (node (lf 46734143692805) (lf 936833944711200790) (lf 46734143692805) (lf 46734143692805)) (lf 1892547) (lf 3506485))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060967) (lf 7379517383576880857140) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132676) (lf 891813891691561016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307900154029)) (node (node (lf 1171591) (lf 1144008871808360492) (lf 1171591) (lf 1171591)) (node (lf 9002857884217955877012) (lf 85221546491912) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 140746079010843) (lf 121510330671253) (lf 121510330671253)) (lf 16443416757)) (node (node (lf 5972877321) (lf 131955757965398) (lf 5972877321) (lf 5972877321)) (node (lf 12685058205) (lf 747682759824424974) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 7674674273965792755724) (lf 15101305045) (lf 15101305045)) (lf 17248952513)) (node (node (lf 15369281669) (lf 1080962877219045406) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 1130504672546062372) (lf 1630279) (lf 1630279)) (lf 7852564549) (lf 3547567))) (node (node (node (lf 2617368583) (lf 864776894858919964) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 7527136373262611120182) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071971074081079438) (lf 1130512371275055172) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 140203907735787)) (node (node (lf 114361021612172) (lf 864791188510081078) (lf 114361021612172) (lf 114361021612172)) (node (lf 1515577) (lf 107762541953032) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 1108016360619688046) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16577650871)) (node (node (lf 221195) (lf 7526983236581629083676) (lf 221195) (lf 221195)) (node (lf 17114341567) (lf 738675560972320788) (lf 17114341567) (lf 17114341567)) (node (lf 15101321375) (lf 936838888352776228) (lf 15101321375) (lf 15101321375)) (lf 3326217)) (node (node (lf 11879637157) (lf 8265060166213724373022) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 1130538757407031332) (lf 40136939708425) (lf 40136939708425)) (lf 7986815079) (lf 3244369))) (node (node (node (lf 13624254603) (lf 819741998096760862) (lf 13624254603) (lf 13624254603)) (node (lf 1581233) (lf 7896125303430559924288) (lf 1581233) (lf 1581233)) (node (lf 16175079633) (lf 1130517868967493702) (lf 16175079633) (lf 16175079633)) (lf 141303419363561)) (node (node (lf 117108525670547) (lf 963875879145463872) (lf 117108525670547) (lf 117108525670547)) (node (lf 516123) (lf 138005084798984) (lf 516123) (lf 516123)) (node (lf 6510288981) (lf 891813885987192840) (lf 6510288981) (lf 6510288981)) (lf 140753999036600)) (node (node (lf 855771350710796430) (lf 7084369465202851627036) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9445602264933595545776) (lf 1071941933398343700) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589668572) (lf 891820484265033796) (lf 140752589668572) (lf 140752589668572)) (lf 3227943)) (node (node (lf 3154485291) (lf 7896071249239915102252) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 1062940781927301158) (lf 57730333745161) (lf 57730333745161)) (lf 16577781927) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 7896071250339426730030) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 1130533260654116912) (lf 59928820162573) (lf 59928820162573)) (lf 7449960523)) (node (node (lf 112711552835717) (lf 864785690951942188) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 1144046260170244168) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 1130534362313244752) (lf 64327403610181) (lf 64327403610181)) (lf 16443662515)) (node (node (lf 118209782145159) (lf 1008918473160097859) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 1130517865075179532) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 114355115524104) (lf 2056395) (lf 2056395)) (lf 9445881521099197104318)) (node (node (lf 1466531) (lf 1144046257217454108) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 1044920335768289302) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925283) (lf 3506487))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 61026049777679) (lf 8265006135112823734324) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 101160975794203) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 130307497500845)) (node (node (lf 10671480971) (lf 900827139535339566) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508531) (lf 85222083428360) (lf 65424767508531) (lf 65424767508531)) (node (lf 1098999269653364884) (lf 1071984265065775208) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 69826975260727)) (node (node (lf 729109) (lf 131956429054048) (lf 729109) (lf 729109)) (node (lf 4362592311) (lf 891797947900542990) (lf 4362592311) (lf 4362592311)) (node (lf 14832803997) (lf 1152999578523074574) (lf 14832803997) (lf 14832803997)) (lf 3187075)) (node (node (lf 56628540203047) (lf 1080963976730689566) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664485213765386246) (lf 1130512369127571492) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16443580645) (lf 3293509))) (node (node (node (lf 4765048839) (lf 131952335355932) (lf 4765048839) (lf 4765048839)) (node (lf 11879702701) (lf 7822320307239519846454) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 107762542116932) (lf 1712209) (lf 1712209)) (lf 16175194343)) (node (node (lf 10134659219) (lf 1008906383028650038) (lf 10134659219) (lf 10134659219)) (node (lf 1405158271937331252) (lf 114359611817992) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1108007568553951430) (lf 747680004065902600) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16577896633)) (node (node (lf 1269899) (lf 9371657643955939688476) (lf 1269899) (lf 1269899)) (node (lf 12819226783) (lf 1130500273425743892) (lf 12819226783) (lf 12819226783)) (node (lf 2089183) (lf 7674674293757002055728) (lf 2089183) (lf 2089183)) (lf 3244303)) (node (node (lf 15637815463) (lf 1080980469405351966) (lf 15637815463) (lf 15637815463)) (node (lf 57730333745223) (lf 1130500274633703462) (lf 57730333745223) (lf 57730333745223)) (lf 7449927719) (lf 3424597))) (node (node (node (lf 1155085) (lf 918823944785068062) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 7896161332227578953792) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 1044943975603830854) (lf 14027432137) (lf 14027432137)) (lf 141303419347177)) (node (node (lf 810733704834072708) (lf 131954280783936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548467) (lf 140754333728776) (lf 1548467) (lf 1548467)) (node (lf 761883) (lf 936856480001851400) (lf 761883) (lf 761883)) (lf 2056427)) (node (node (lf 8191210140077751713934) (lf 7379562406379015110684) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620096901296) (lf 1130538756333289492) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 843877) (lf 8560226106682844512324) (lf 843877) (lf 843877)) (lf 3375405)) (node (node (lf 11745452171) (lf 7527172396562072010796) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 1107976778201088038) (lf 128107132035269) (lf 128107132035269)) (lf 197919140266084) (lf 3490145)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 1080973873409228846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827885064449117683724) (lf 1098975076504469552) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040943787)) (node (node (lf 25840603750411) (lf 918828892922937388) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025317) (lf 8265105231896812109908) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 127553751547992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007157)) (node (node (lf 963870385950048390) (lf 963886874261880899) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499765) (lf 1062934733606715404) (lf 499765) (lf 499765)) (node (lf 6510321749) (lf 130849266401288) (lf 6510321749) (lf 6510321749)) (lf 8658083905)) (node (node (lf 10773348927599370608674) (lf 1080958479172468766) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111478853765) (lf 1130534358420930582) (lf 117111478853765) (lf 117111478853765)) (lf 1876069) (lf 3391803))) (node (node (node (lf 11074183301) (lf 123156241842243) (lf 11074183301) (lf 11074183301)) (node (lf 105015105872015) (lf 7822320306140008218676) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040730767) (lf 1130531062167699512) (lf 16040730767) (lf 16040730767)) (lf 1080994218401956012)) (node (node (lf 11745353871) (lf 131953073610798) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855638) (lf 90170355646472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 1108013062084804712) (lf 65426915254343) (lf 65426915254343)) (lf 17114783987)) (node (node (lf 466953) (lf 1144037459110920259) (lf 466953) (lf 466953)) (node (lf 4228309039) (lf 85221681332238) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 9445561710542689075222) (lf 8523620447) (lf 8523620447)) (lf 3350935)) (node (node (lf 10847144912192639614982) (lf 7896071241543333707806) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118210990497927) (lf 1044925283906158628) (lf 118210990497927) (lf 118210990497927)) (lf 15906676933) (lf 3293511))) (node (node (node (lf 11208417415) (lf 774708756708950046) (lf 11208417415) (lf 11208417415)) (node (lf 16174686383) (lf 1080987068085829686) (lf 16174686383) (lf 16174686383)) (node (lf 184724396580940) (lf 1062957274601717828) (lf 184724396580940) (lf 184724396580940)) (lf 16175194287)) (node (node (lf 1220629) (lf 131953609695286) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 16845045768) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553853078) (lf 1153003976569045000) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17248985321)) (node (node (lf 846763051944411276) (lf 1080958479038251036) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 891797948303196180) (lf 1581121) (lf 1581121)) (node (lf 8657838175) (lf 1153018270220746800) (lf 8657838175) (lf 8657838175)) (lf 3490079)) (node (node (lf 15637880997) (lf 9371954882630858309662) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874309) (lf 1130512369261789222) (lf 57729796874309) (lf 57729796874309)) (lf 16040927463) (lf 3424599))) (node (node (node (lf 9887797121270128132100) (lf 963877533244899358) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 8265105220901695832128) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 1071965573368102982) (lf 15101206729) (lf 15101206729)) (lf 132507057660081)) (node (node (lf 1237015) (lf 918844286085726280) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 698140415009931276) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 1071964470836232200) (lf 1827037) (lf 1827037)) (lf 1711438234930348092)) (node (node (lf 532511) (lf 8265006121918684200988) (lf 532511) (lf 532511)) (node (lf 614467) (lf 1130494776001740822) (lf 614467) (lf 614467)) (node (lf 843843) (lf 936857580050448454) (lf 843843) (lf 843843)) (lf 3522861)) (node (node (lf 1417261) (lf 1080976072298299436) (lf 1417261) (lf 1417261)) (node (lf 127556839325892) (lf 882802294390292528) (lf 127556839325892) (lf 127556839325892)) (lf 197919140249672) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p23229 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x386e0c7822f1c35137e2e884de9be3154c6f84e538ba2394a76ac0351bee36e473d4ed39c3217ea768c7f30fab209c3ea4e7b86f6169473d4ec9832607a2257c37d1d9112ae25784aa9d9f16f431c439586f60e52766c18f037d3aae0c785d31d55073602f819305920732765c5d1077102e605c80229d9313041dd4e83831e3a0a763c5d31d1d3b16037851a9d8716942e685f89d83168c7314ebf8c3218e272dc74f1cb617e275ece5b0e9d1116222851a9d770e1403084d50789202e410880a88a7101428d444f889e142c2294755903e1d5275cc20b0b5610647534eb78f0a0942129c18f04a5205632687750f4e20523cec8330f3a0bca75ac6090b393ace1a7872b06e53a3e0c78e8e9d6316d430c86690c790ede1be83b69a9f0ae47484ce19a9e338225dce73014912e625c850109750eae1c183aa8eaf02943ab87bc9d5f14dc0b04ead8a22142c26b4253837a094c3c2c7850ed53aae15c81be9d470e0c01e8ea29d5310142284e33831e38ca753c6130c513a2e1be82bd1cee3a4474587be9d4b0e142da803d07e63a8e21683a89d4317541dc4e9f8d7e16722ecc04d0bb13a762bb8e168ffb20843fe85809d37063c0258e338bb638ca74cc6190c793a5e1bd802d07293a562ee8e169c3f111c06847b39c3e1eca749c02d1d013a460c785dd037d3a3e11681bc9a9f05046a745d986fa176425f83ba9d1b0d6c404c55b02e5086e4048774842b086c10a831289bf137c3ba4e8b8fde1dca744c5a10bf53a1e2fd8e859c162002741c22f03793a061bd85af092e0e5226fc7a70f820ee226ec4dd0a12137a73fc48709b539f634985c30b3939ee24c83949b3b0e0c6ce4e79857a39ba404c7a7101217da73bc5d9098e0eea3a6c7ef0e9937e60c68df89cdf063c7374e75831e0aec0df8e190bf939ce3b7875790321d5a738c00d00160462737c5d300a606fa158c4711bf50ab615882f7055939b62a883bd09ad39ae2a4856c88df11bc2a585708243155c32d8710823b048400a811c895b1b242564e69880a1132321c0d701ed11f623e872d0ae518fe297856c8b0b190c2c2863e9ccf0844732c82b0ef7205c3bd477f8f5e1dfa731c5d10bf539860f782389cbf171c0d844ab8956146a72ec0b70045046e06b811a9cb71e9c4044e598b7e36da72bc5d300ae39562fd8e538e6e20020d0c18d005e08340d04e5181ae03ea727c0f5055539362a8851a9c7f03bc71f4e4b832607362f781cc9c9314c46fd4e4789fe140c225457585d20dd22b9c57509fe15ca41dc83b0f4b0bcc3d787a49c8b0afc721c8370f2b20743ca4e418706170c1d685370962058a71fc53702c505d61ab817482cb05440b24e3d85d20db271dc54f0ad938e621686389c6f122434e4e35832a07d40114e17809a385a719c2bb037d38c605780d09c5f01340158e169c5b1d1c39bc7370f760ee2715c5dd07730df41dc4e2986fa015c1dd4e2785f60c3410f4e25832617ac2ce4e238f5a1d1a710c0670ec71d8c70fc8210e913876402878990321e2270dc5f9037a38663d688008fa31fbc3e84785903e1e1270bc37d0772385603387bb103e1d1a709c3ed07a62b525bacc4905222dd224fc49f1c2320a43ebc81d0fad1a662ce86f50d32146a707c33906cd1bf618d86fc87270dec1c94e0d86fa0ed2705c81f0f75382628385190861381e534817f139138160c681a09c07016c700c06308991a5637a86949bff0dec2d283df072537f620284309bf7152c2b646958d2a146a6fcc2910b4e00cc0d14df78b4a0f8c2fd4df58ab60d6c38b44f58a6a0e6421844258646189c380417382a605ca20fc41f09ea10926f9c51f09da15a26d7ca850e3e2a9a1bbc40b0dee155c3308717060218821bac37705ea0dd239dc041074d1ce6004873b0e71096612c8dae9be30d6438c47138b4e0682256c3550e2512a625484ad0a3537be2e685fc9bdb0a141894deb8a6a10d26f4c6af0dd9379e1c283f50bc60f126f2c04101f5378e40f88009bc3035c08f47198de61c623cdc8130f35377e1c181910086008a6eec4870a35376e29a851a9bb337542fd4811903e20426ebcb4b1692146a6eac7691005374e2e3804307511ede3f787b68ed320843b1473f8e7e1da203ac15700e9374621e843b0491373e0c981cc9b9b035c08c4dcb81e603bc0114dc98a6a12d20bac55902a602fc0ba4dc382a2370a6e3c1930be207326e2c32b06e51d4e40c87529b8305446e0480d903220323f0c8210f65001e00380010b5618a41c9880d10321ed23edc8330fb51d663ac87f28ef3209c3bc47df8ff21f823a0c7410fbd1e5e3f087f90f2d370e29c8dc1865605926dfc7b70fde1d9a6dec6110805363e29c8d8e8e271bcc3894dbb8bf636e63d98821100536de30c863a9b6b1e3440e88289b6707cc1224db19062208a6d7c32906d936b60ca8197062536ae0f982248eb3209c3ac4da99b3e0d9a6d3c32d03e6095c0d28da5085608826d2c1a5065a087a6d1c3870712146a6d0c4850999367e41287aa9b3b170c1d547ad903e1daa3a2c7450f591fee39b87fb0b011e0e40b87828f0320cc3c04d9b81ae008a6ccc15302e9365e24384b6904b209c412475d90661d723afc7f90ebd20c641988309b2b0b8c6c9c32706d936462c08801103e1fea6c7c15101320cc40b247438e861d6a0b1c15102c5) (ReplayFast.packedGroup 6 0x1cbc1b94fa7905a1f642b44fa585ca0dd27d1c72906e53e86732820e9f371aec13b8f9a9f3f0d2416f83709b6b36d414d4f9d81ea058a7cdc83b0e193e6635d87089f2f09bc1ba4f4b9b621c223efc7df10713b763d3882c9b2702340b24d3d80823b7216cc34905b2364a672c1c10485335e299816480ab34f4672805700aa335a672cd3d19ca014c66d4d3d8092012c0268d3c9afb16cc7a545b78b6e16e46be4f95806e3d6c6df8e809b3701646cd4f9381ae377a7c8c5dd03793e3e7108f4a9f1b15dc0de4f8b80b609027c4c5a700561d243a387690f5a1c4c0d18ee505e70c740f782f29c5f0f6c2e88e2e8f0700ac7108f7885e7174c0258ee51d9a09dc19f82390f060bca7c3c5d31e5d3c2624e8f08846b174c2fd42338b4e00ac2e980470e921d1c3b487ad0e26068c3ff8ee51d9a09dc18e8233046a1dde3ce877704213e161ec8e169f0710ec21a4f8180520f947a04f6d8b8e3db27bfc5551b311a5e34b828689931f742644f7d807a0e9a7bdc0271ee93de62d38f4a9eef171c02183ac9eeb3c3c0334f738f1209427b8c5a71cb5187e30f81fc9edf00ac0334f0f8e9a3c3a6ecc5a70b9a37647a54d89804e011c0334d279b12349a7b6c04307553dae403874d00cd3da601385cd1cb7396c0334f67881e0e4a7b2c2371dc911161f884449b3b16e41fb8444902f01046ce4445807a205a221c44308893a0e2eb8e829ec711743e7874a9ec3175c3fc4f5b85263d6a7afc40f1ebb16cc1c94f538bae009c7a94f5b8b62068a7acc5b31dd53d5e2ea8f55804e385a6c4c1411b113d4e11b80671c4606f27a8c3f307513d3e1e985f89e9b36ec1c94f4b805e081c7024e5580ae174c2d283cd1ca93d263eb84fc9e8f37542fe4f45806e0f347a281a29c3b094470e85fc9e8b1da44018e629c9b121c72645098a1215b27a1c0370b663d0414887b90e7e068a7a0c499072917fe1eb85fe9e7f08c41284253809e08b42e982529e7b13041e883ba9e7716cc7028dbf07293ce66ec87129e6f1da440185f69e6b154426b4f338ab205ca786c2b91e193cc629c81629e5f169c2fd4ee78ba63b8a3c9c5d31dcd10e63c982be886710cc28184389cef177402b822f1ced3bf62e883d307721ef470587cf10023bf2120c2410bd6373a08dc0d71cba046a774cee91dc112be02a84ae8c37186c0364f2d881e18e23abc0511d4208c43ab4f2b8a1e1464226464d84621932794c3af089d01b603681fc9e4f3b8420a87b49e4b0d341b94f23882637fa790c2f902c93aae0298eaa9e3f0a842594ee79dce3b1a788cf111d8d3c767058e2a9e370f1c2fe45ff9c56382c2ff4f198fc23c5e40185fc9e2b0e4c3dac7b51e271f3c22e4f118f5a17fa3fbc6190fed3c3e40385fc9e1b16940df4f0b8b4617ea770c0311dc13c262d783949dfb11742fc840f1df93c1e2d2881a9e0b0d4c0bb4f038cbe113a780c32b02c53bfe1a6816e9dfb167c1d44efb86a605ba77cc27f01b93bde0c980229deb14e40b045ff900217f62ff85770bf93bce2df8ed69b3b12c46ce4ef18ab605da777cbb5176e146a776c55902e13bae20a83929dd336e47714ee79c323b8a763c04f1d8d3b962e981bc9dc716942fc4e738bd20f12053c1bd1ce6029a770c4151bfd3b7e0288e7a9cef39dc7154edd8b7e0ea276cc5090a221132760c35105993a2e04080229cfb153c6cc4e7b9c5617741168e778f821dd40de4e759bf6152c7514e1b8e5e0dd26a7c5a10bed20ce2ac835b1b31209e36f8374904317c41e2481f8bc60f1240ec5d31ce9206e2e98e1a9033174c2fe481787063b62409c3d71d811ffe0238ec68ff3012c74747f7870639f23f7c0571d151fae1be8e768fd3015c6a74713831a1c4a0cfc18d033d068e0c681a282b705240ad439186f60e421cbc37b072d05ae0a5816a8373063c0dc43bb86fa0eea0dec18f037906ee0c781ba8f5f0f8c73d47998f5e1e623ecc7f90fed1f2e3fc87d88f4f1fe43e5474f8f4e1d3a39ec7ef0e791efe3f787be8f93205c3e4478d903a1e323cfc8270f3d1cd641387348f8b209c3e247a190661e823c8c8330f211f9e409881a8f9f20643e7475190421d42004c81f001116063ff858089fb1fa427e47e58fd613f23d0c7e509f91e7e3f384fc85e71e8417947358f3e0bca004c73500111cf639e80089d5f05447574ea180a23a8276dc5331c753a4602b8e908bb30f642ec4e5f8322397a71bc6f51c6d06862d681a082431bcc0904e2b80ae38aa39dc3830e7509661a5825881bb055406e469d8dea1a720fec19503f91c4637987108e2b1bcc38a47178de61c5a0afc15102bd05860a8816082cf05440b341b1832206c21d3c383074d0eb61c183ac8c431bdc31043c5870a0f12143c197050d05c60a9817082ef054c0bb416f82a605ba1d4c38307510e961c183a49d7717b475d4df58de637d26e3c0631b8d374e1c18dd28977063c25d81bc9db310a41d44e87860e0c0416643b58ba20df474383b49dab0f8c76a4ed38bea1bb22bcc5790c9906fe2e9818f1da606fa114c0b51b8d088e11182f904513a8e28184508fdb197c34447a389fa0bcc3d187ec9cf700d473d4de389fe140c226476b8ba21dac6f18e628f7716fc751475b8eb60bcc3d1c7f90f451dd63d387748ed7063c1be876b0f7606fc1dd82b3097a047a76bc4050869)) (q (ReplayFast.packedGroup 6 0x211617d830d044a223c0ab81550322008c2c481b102a20c0c0a98863108a36540bd8898911f1cdc17d830d044a05541818157204640ec81388a1111e09140c98023070640bc58f902d1785223e81388a102aa055c4479033115a33045e1822f17de064c8168022915b223c450851902aa143c0ab8417115a3254225822f070a3bdc5f048ad82aa055c23988ad1152008a819c88f02aa055c58f8b23045e2c140c98023070640be4568473206d409e8179027163d40be103820b178540ae8158231045a2fca815c5190a1e141c28a8b2f045e375a811c2fb061a089428c8507182a408c583473785f60c3411285190a0e1cdc60a8b071f06408e81c8ba9041a05540ab88a1082e10646038bff0706008c0c9858b07520fdc0f34f83960e30540aa81570322377c0118bff070a10642d5803118063e0c1c987b9158e1d3c8174f83879e2b1a39bc2fb061a089428c81550606141c0ab902b20661cdc1218f830322377c0118437070a408c5828afb161a2c440278e7b079e2aba811c20b207e223a7c1c30305f60c34112902b0e6e090c819851902aa141c0ab902304163e0c4478023070610dc81fc8a108322f641168b32a0472c1457d8b01045a08244474f8385f60c34112903304163e0c105847311513e0e17d830d044a40cc39b902b0b1614642878507086a11344508f83206d1cde81982fb061a089481585190a0e10fc21a8447087e05540ab90230416228481b84170706377c5f08c6d004633842ee80570b1606841d48761078e1cda811c43f02aa055c81f8b010412228481b83830046166c2c585910b2e22a481183a8a07f111c588843f162a05540ab81911bbe008c58690370792246c480860f07f940f67118066914305540ab889f1142008a81bd037082e104c5865037962a1064628503385f60c34112902b02aa055c5f79033004606442c5903718be3e0c63d85dd163e06445e1802f0b1640ec1d483c71c2e2b9281dc5190a0e40e623384349f07146428390391f060ea281cc3f303cd40de17d830d044a2fbc0c88bc3163e081c28c8507071635f421b8761113e1eb420a8c91206b40d421d8c7aa06b177402b9034a0670bec1868225205640cc58f50359d1e10fc5a3503397de0e1463d85dd0706317c0188ae5079e385a815c15502ae064c0118383070a40ac58f8c5f18f600c48168bc303a62b9465983e72063174470b502d8706317c2d98031070a31ec57283cf205940be0268066a057141c28c8383086e0e1444e82090b5a22848158b0d162200dc8178b1b0ba20f3479c502f8a0e14641c18437041222848158b0d082640bc58a502b84120e0c0178419082e31448158c5b205f19c4456502d809a3e3a815c209070a0e0c62685ad0ba240a679b8712913b0e141c190290416228420c841718a22ec462681d3159e316c1ed889d090222b2814c15502a22c345888b010b5607440e98b09155e2c6c01683e70ba217e440187e1072a124c09c80f915f922465918b1f0b420bec1868225160e05541818157160a0914117888f04122c040c88ddf00462c341c28b1100ae0f3440d488f82aa055c448888f0045409e1048b00a04b00fc5578afd0272074458450238c1e079c0c88023035e1672810c62b0c62167280fc389070a136280ec5bf0b7a12ca80dc5550d9e045426d461d8dee187428d5019832a064c12140738a6e01cc035851b05fa059280bc10d0226008a7ffc2a51ffd07de0fb8248a02b0e0c1c3842ea0270d4c2aa811502e5404629e853f1505403e1a9811102dd403604a8166a017144428584daa007097c801500988ca3aa2803c53f0a822712802cd771a320f3c6c04e998cda3a62801c1c1048d381e05783c3089d2a5629386a50e06384425149c7952a271c0c08e07200536466c885f88947121427284a2a00705fc53343558d920d542ab87149feb0c641278ff4a003119c6fe4fff8b8a06c27fec60d0ddd0d661ac8ffb8d8e154c38a424b88ae02d4068424784960c041234ff9816a197c13182489fef1c943638120884b14847d384249feb07bc1084ff3811e05827f8c25d018609227f7c48f01b93fb61e18e689fd73aec41082cc9fa73f4c4144fe9868e151c385428b85161e727f3c34b04c20db27f2c7311f5d0ac629982b0952b271c4e48f970e62060454a4fe385ca0dc27cbc2e91f2d272639782750ae90a36146815a938f3f8c4e3446f8a6611ba4e3c9c9138e26e413a8e1a9fc7271c17489b89b870cac06f815e8f97119c067478f8efa1d0c0ad478b811e370a27cc29b0f161e3c3ce87cb09f2128a7f0c3af08a93f7e31385290e053f7629484249fb711cc0684fd984ee1a947de4fd78e4a19742564fd58a9215c24e3c35f0312271c703cfb91c0d3f26393854d1f913f4e3eb84a29f8310347e04fd18e7a1602724c6330c5a167223cc4791c913f3e3978fa49f9b0c7c35286fe899b1f7c2664fcb85ba0db2759c26b1d653f2623885709f8f11e4298856c9f8702247e14fc59f7229a27e1c08300453f0605580749f7f142c21a43ab8b7e0eaa76ec3671b3e1c023cbc797057d106e76e841a9c870afc72187089f731cb47dc4fbd863e36d437f4fb786623eda7ddc48b01b93ee624185729f6f14cc6c94fad8a663eb27dac6230e013ece24384d89f630f042ce4faf88e215ca7d6c54b0add3eae1808da49f53) (q (ReplayFast.packedGroup 6 0x17f275fc43b18992bf60138803100e1da43a68f7900ce2ec40a2804b185607445ec40e18f6605540a881571bbe038458085a7005617f4401876903460a24097813b15fe2bf4321c0410c85038675e815702aa377c78780e0975b109c74c40e1804e05540a98067028a04bc0258bad16f203845d24ebd9e8e3de2150c2a10f65333e66785eb0bce2fda667cccf0bde2fca738c04d07750a860a082a0854b05540a8803f01f10a861528aaf05422b2a72dc43b15a50a8615085cb0b9e174c5788ac30586373c0e8822b157e081c70e42a1806216940aa81510bf63b544018ab70fc21da41ca8e811afa124c5768abf054200fc07e42a58b4a05540a88e5b0bf63b5440187e10ed205145578ab7006235f41ca8e81157e124c576803f054a03f272dcf170ba617440aa81570fc21da43d78145155e2b4c5618ab71afa064c55f803f070a008a0f2c191032607926cac383070a0ffa619c3bd138d307e0aa81510a0e145407c8f1f01ed2dce5ff8c0713c716fc4f149fb8b4a169c5ff8043175127a62e785fa93c7109c1d4499b87be3ba24adc3e50e921d1c3f08e0b1d26176460f86d5184523063348ebe8b1b163432047b3958e0504606473782762d5221bc5dd07aa385a106c4270b09001639b8005041a2ffc02087b2841b00145838c150e6e10dc1068ba9007e1ece5638b550276303221bc5070a320e2c21b8005160e305420c873705f60c3411288c1007e1ecc0d589e88f672d540a8895b07161eca460c005160e305439b8025158e2ea420c85ab03421d9c3db839300cb0f946064005800a019457248b782a6271a032c0050e6e230462f8025163e01945e1803f117101966be87670e9a019463d804d079e019a032cd7d0ece1edc3a687610eaa01946c48f59116e2d1a032c3e100ca324421d843d19822d1c0348231014923060208ae511732dac09d8ca2916f10f4648407f80d201fa002c00501a610fc06448ad809a16841ed85d11cb522861608c2e913b111c066480f87da111c63b480b901631b41f58c7290170f541ec8c888f67141c28a80eb096a27ea3c3c6a501d62dca2f2c39304ab1ecc0334079901e1edc1c9400580f208ac39b800515d2095455743978ed21e1a12ac20b04a21e1c40587691d7206845678043157d0016186830300f209141158737004a001481382550b5a3814003cf730ec90016186830300f209141248737007e055c0aa8ddf045600940a98005000e0e5c2f2820b04a21e1c4058eb916ba049c09c888f970e30ac40ac2c11ce1179658683cf0bc90e5e0ab81551bbe0e5c033400784562c8c631820b03a632dc1f38e1c800b055c0aa8ddf000a001a1cbc7490e961f843c4825104162c3457e85ab1f022c62003c15702aa377c1cb81d1000e04e40a28b64800f184c5848c2b04161064003439796de04e40e88c44800b013400285e5072e318c63f83e10f0b10f464a45e5961a2c441f0843d16290e5e10582510f0e202c3a88eb900fe313421e903684ab409c5808bc704a21e1c4058eb9176201045a7815982aa054c09c8127175a2de4070c2c1023101e639b82fb061a08941cb9027102a01e455f80e10f0a2e92070c39700f2223c55f82fb061a089439b8815204e00940708dcf02b207645d68145177505660128abf03da2efc1608b790092056403383e7024e2ec40208b4e82b317342d086130a32143c28385150e921d2c3a6880b0f12201c3148f3f0bf2105c59683db19c210f477740e18b9617c42f28bb5177e01342d083db1cb501e62d6888f05f60c341128737072e2054309902702a206843b2880d1d7218a420b8079159e2b5c0208159156d01e644782fb061a089439b8397102a184c81385ad03421d944068629082e1e2475c876704a20954117889d00f2228481b4079831a409c39b802505f60c34112851902a2143c02088ad16c6112c45b895f00f203841e383f31bb23232070c8ab02a2257c4fc80e100ca1cf245bcb630d12076409c8c32915b0bec1868225114311cc0a8895f02a605ec4cf489d82a22f645f0804116a60566239815912bd223e17d830d044a1cdc1cb8815204e00945808aaf0b5a38143b087ad111e2c140258e82911f2c042d680251c0a1da4401888f16360764448cb09028a2c62447c5cd0bf20fbc58c4815a04e2f1c2d68b2303421d943b387530f6e20540208ae9108f04cc5b748159646009428c850702a610dc631841913c6266c1c98ae90a32143c2838515079e0f8403f8c7f192a027c21e8dd6872f1cdc17d830d044a14640aa81510a0e055c6ef803f086e0e5c6318b2316de1064105815912b50e5e283851902ae05546ef84370e6e0bec1868225007e055c0aa8ddf004a06ac40a820b072e2b3c5ae884717b21e1611785d7009609443c281bc908f055c0aa8ddf03a204e4615484587de315a1cbc20b02a210642d58eb913c6256c4f4880f045e1edc1c9839701d62d4c55b81d307ce2da240ac613155e20548128b04902b08bc2eb804b102a06f239bc2fb061a089428c81550606141c0ab8737111e06440cc8ddf1f06008c21b8385108a211c105889d16462c345888b05112209141178b1b1182183c55783cf116d211e1c285070a3210dc186815106062c7c6608c5f18f622841228bef045e22e403d88469143175401881d315ca32cc1e78899809a218e0338ebd1dc5) (ReplayFast.packedGroup 6 0x12ec0e781d71b122f0c65987490b4e1f843b481a31eb23d6c6fc828918be33145b58041096203f2083c1d501ab12ec6c48e2300d2011c5f781071736063c0138d890e921d1c3a687e10ed2382c00488071c5608b463d8c15057a3b34737857f0bb632cc39c8d2701aa1b745b58c410b6e07745e145b788ae14642838077086a3d647ad8c5f0b6e01047a842bd857206dc15e8c411a4e1b7465981db1e5e2f0a083cbef004e011c25d8d890e921d1c3f08e0b1c5631ec61987ad1d9a0acc0834c338aee174c2ed8cb319923aec1f98eeb18bd12ee1f58ca2820f1d1c705815502a638ac63d80611866048a051c2370bae12ea004c18f0eaa1eb40de81b9014615fc083800890c70fb42e98f70901f0f54407463d8c7a218c6284f63980e32547418be09e8f30441ed8c029e7f05e44384007800e3de278fc3d51ead3bde5cd812d18813ade1178eb71d053af60178ebd015e2aca774cdd3084e089275ec09d01913a6636384d69c2b0d8c4734dd9879a17447714a9581d22a526d2c5190a1e141c28a8b11040e3bba69ecba5045a2cb2644cba51d8e2efa5d6c5970c812cfe1d78ebc963302d40664b0d9ec6019a580c1d317b92abe013806680ff0f8403f4a239446315c1f08c8894470f941f58c50941330ac0a28c5693cb2d940a28b58930b019c7118e82805f00bc06948c797c20f845ec41a782762f9a03fcd7d1b7e3d62017c02f087a0322017c02f034e31dc01781a715c201fc65b85d51636009c7c28c9e90a32c145f98bdd05422cba0d3c15702aa0bec1868851043e064400286790b6a119c0d380230b2a18e2450c027005a2c3244cc5d51c2d21460028679108f119c2c2483d95960bec1818af506de0d8c50d47b3852a2822071c2db055501fe00286190cda038c03f85b50c751d4e0158027160101fe00280e3151a00bc3d98b1b15c2316c013807f177e35f42d987670e9a1d4c7c78d89009a211a3a9c3cf0ea501fe03f85c1107a3a62423cc77088e2d0a422c03f1ffd20f60a98461138d038e18682fb043e038c03f815702aa377c0a9843b0f0f0ffc4e34753887631da1cbc04d1c2a1762071c5df000a186433682fb061a087c03f850f06060e5c071871503a61d4a071c5150bbe055c0aa82fb061a087c6ef80050b82064430c850706121b7c259869d0b3a004436f830d01c51d4e18683030cce10fc121439785f60c3410f807f02ae05546ef81910a0e145436a84b3034e008c071cda502aa054407e86111206231c3c3885080ff055c0aa8ddf087601f45698acf07962b7203ec07d079e0f94639407d989a0f6462b402f800a0c340aa82fb02ae01f4071802f00fe377c10f8a8c80ff10ec03f83e707b63afa03fcad3079a2b3a017c00501c6186403e87b3061a055417d81570c7a16fc6ef821f072e2abc55f8ad7040e00bc7bc83d30eca2b4c3a98447156601fc3a8c40f0c810e5e1cb807c8c7b18f41f383ed18a118f656b83df159d038e07180d2872f0fbc1f68c8881c701f41e387b3000a038c31e83ef07ce0f6c58c8241072e318c2138d3d108d0e5e21e8bbb167e081c7bc83971e7d090628c850f0a0e1454777824118fd18f607187b3155e2ba455f82418b9a169c79b8f7881c701f43d9830d02aa0c0c0ab8ddf01c62abc5748acf079a2b4c21e8ab3049208c40ab815503220e14011815108e6258c0d389e500f6119c51140e382ae05546ef80e187ce211203ec0e11dee090458c802700fa18f481880e28c7b01f478f42a5994e3b0c62b40eb808e2cfa071c02702ae05546ef815318fe313476185a51006201c3f0874d072a019c249804b00920a945ee8b8b16be046409c88a080fb3bdc070898504822c64013815702aa377c00285c1032222640a88619175a3afc1bd85a5087e10ec59b8069008e36243a487e10ea20e541c98493081e18f40ff81a7034a01f401180fd16be038c075883d0e712eb677b80e120462c62546c5bf175909063d98ef701c22c6454682411f062eea546ce2f177526160708b190a32141c0ab8155130a377c218889901c217d46448c570806105454649858f663bdc070902304823e0c0708bba91331ecc77b80e11e8e2c640139025113240c4120c5f50a32143c28385151dde1e0c6ec804b008e012463f8bdd166e2e2c12082c103d924066268e2f1761226601385f50a32055428381571bbe10c41fe88992062313244cc027120231b42e88898920306440aa815102ae10547748901130a174401181ab007e28f40728b5ea04b3bdc3d980e11e8e2c642fa851902aa0544283851502ae0e146448f83177606446ef802318ae10c4201803f082a12d45b2898501ce2a2a7c1c7831bb2011c6538447167d3dce2c986409e8f3bdc7a380050cda1ecc28c850f0a0e14547b98f8320463bbc6ec8c7ea047009c8184f83960238bc5884f73800a19b40aa81571bbe3dcc5868b23162200b4761804d1ed53dce0ab81551bbe3e0c6318c7f0ba23dca7c1c02702ae05546ef85cd1ee6385c6264f73804e16947718803100e1f843a6839500ce124c02682a502662d7a7a3c0050cda3c7e3d98ef701c205540ab83851632329c6ec8bbb0322008c01f813316c93bde0708adc9d7b1464287844a95fb015c40d475788da271a150c0690ead03863d9815502ae0a840708aaf159e377c75e8abe81c31ecc0708b0d15fa)))) (q (q (ReplayFast.packedGroup 6 0x9c5838b1115fe1d545918afd025a168c58486d7164d0a862e9802f008a019c3a387ad1dca0a841178e1718050a862e98e1718fd0906017804518222c6c5f58cb7004e26120e3c241038e1e4c63b41c787b60a82052c069087e00bc034805b0afe1fdc0528c7716362fac0138e94814b15fc03481c70fee001430c802f008a02942e88e170772228401387bd0b7e2c543e78f2d08b902962bf802f008a02923fbc80f191a0f6c636475596362bfc5828b2b07b61fba0e3c0050cda00bc2bf804502a602940e3802716360f6c20089c6838f00bc022857f00d2016c002866d014a28343c98e9517d5029663b8b1118da028e01383ed1ee901a62bf802f008a001428c850f038e17040518c7718062cdc5888069054236243a38755014a08c43fb8c7e85430fb463683c707ce078462640a3805e011415083db0ba22a3402f8f550ba20f6c57d8e2d01452a361ed802f008a28340138b0715f639ec5824a0d8ba20f6c70b48b98b4a0e4a150c00518222d0c58d8793054232dc0e385c10afe146428787f78fee19b422647f78c321464287863908ce1132387c6190e1e19ac33341c78afe00bc02280050ea6090403387490ed2071c3fb48518386090a3fbcc77180636943898bb4838f1d4c002857f048240c401781e7038e017c0228753000a15fc12080670e8e382c3a48769002e30445df8b1b16862e5c6be8f8f05421fac62d85b1196e32fc3d8c7f7197509067138f470f2631dc58883ed07ce31b46268a8d04811e4e1ed83d9193d1e0e5968ea1178d15fe01780630afe079a1f8c3f113c51ce62eb8e83037a08dc598457f805e01740318061008a001421b843b0b6e15fc60c8bff17aa2cc46088b0707ce3d4a2bfc57f0e722d245a18b2f1e0e2cca39cc0a30e8e1d343d688070bb61ffc7b08cb68bb72fac5f98ec317b116de1f881e08aff00141e381e101c212ee62d83e5193d10de01782bd80ba0332004cb3b171e2c545f080a3004e01a411680088147362405141e1884e374a083c63908c2113207bc85117a903561c18bbb032605540ab80410046017c0978b78814704a457f407f82aa055c2ca859700450016002807f08da3242002c8b7000a15fc5cd806101aa31ea004c0090e8d00160028cb302a62b944e383ef19450016572800501ee2dac051843717dd028e00280a301ee2dac0838bc3182a01fc648804b03c21ec43d68e83206a33020f0c07f1922367462f85b30b6d041e0ef8139188103de051807f19220c340aa82fb02a200e40838221034a03da083c15102ae119c04d40a380fe031c648400580fe324458f8005020e31ec21e843b168e33040348ae5008e075c0518bee820f054c4e380d595ca0f64651407f80fe2c7c2ed803d0706041c5a380d51786051c572802b008e1ce43a78bef03c2310415e80670e921d1c11987690f5a32cc7ad8e33198a1b5466441e195ca12ec2ed838300fe2c7c01e87390e9e2fbc5728783020e2d1c02380d5178600ac0a38067046607846594739820e1ce23c1c1070ee7115c068474f82aa055c0c9806300451ce6287851908ae11322edc0d51786317c2d9803708ae141c28c842f020e2d1c03f8b1f02a2055c57283e1008e019c1f9874903fe1f843b4809b072a068c01c80e916d50fce2d9803703733884702410780fe2c7c08380c11829041e06a807f163e115c28c830d02aa0bec0a8850702ae0934110810715ca06e402e85db0136008c217819317de12ec02580d5178600ac0a989c700ce0fcc3a68cb3100e3e1a2edc07f163e2b9401c88b88b6f3e0465141b981aa01fc58f8457061a0bec126822115ca041c0aa815702a631ec1ea89c703722fbc0c9805b004600f401c83fd16d610de09c81d9188106e606a8bc315ca00ac21b410782a2141c0ab8011202a026a06ac07f163e05540ab8191007603545f782bd020e377c0118c5f070a31ec572802d1d29041e2bf8b9b03722b9460a81db020d15fe0948ae4837306e463d82bd01aa2fbc02c8edf168d06e602282bd01aa2fbc03f8b1f0076115c28c81510a0e055c02e806115ca2d1c5cd857f18be10bc016809b042e3054116879300ce32cc3a387ad037a06e42ed82b919921b74620457f80c201745728045168e2e6c15e80d517de01fc58f803b0afe32cc0968c4103b6305411687ff0ede1dcc3c4874d04a2019c0ff80291cbe0a745b5457f97362d1c5f7830d06060c241f981dd03be30541218c41059608b415c8a0c81ab2b9406a815502ae0f541f08c7b18be018c6ef40d588ae14642878e0300fe2c7c0ab803b08ae05546ef819100460e140a989c703a60ff203fc07701aa2d1c03f82bd0afe2fbc02d81cf000915fe03f8ae501aa2d1c03b857f196616dc0ee80048b6f01640ef8ef68aff2b94013804b00ce1d243f0807f01aa2d1c22b85190a0e01dc21a815502ae17d47708c5f1bbe374c02e840080ff2b9401380d5028e2f0c03f8cb307da169c2bf8bef00963da403387831f1115fe57280d5168e01dc02d800503aa041e09f8c4080ff03545a3807700fe2fbc0eb805b005d01fe5e1807f18be041c15ec4bb15c9041e572804b004e054c03387471c16271c1f98e2b18f501fe572802707c201fc7ac8c150f72075c3a78bef01fb012c03340d595ca027422b851900ee143c06a80fd1c0200ba07ec10718820354013815502a2) (q (ReplayFast.packedGroup 6 0x35409381d9028e056409c800b005e00e4012889916dd056644c8c44828f2d7c09c8c2e824f002c017803d00f90356002812700d1025e06a80a5001600bc0028069012e002c017803d17b22f741e78025027722645f941278016025c01740d5801600bc01e80a500fa00140348097004a012c03387470f5a382c7418e2b18fd0296005802f00d203540d980e1009600ec01c803d004a001451180a5024e2d3c03383f30e921d1c0ff87e10f5a3d74741840f1d622dba093c03d1446012c01d8025000a019c3a487470fc21eb474181271f020e4c5dd8ca7081e0fcc0ff8eb0824f00ec00285b3178e025e2da86190cd218e404b863a81ab01a4093814703b204ec06a414780d2002c017812700722d940a281d916b1049e005802f0072069a070c00b005e00ec0aa850f0a2a054c6f381e30dba0b8408c84da81ab04e461c40a596ba04ec62b4069800a01a405283c70f7603840528069000a0f1c3dd84ba814b02940a38beb02b231dc06a85dd038d0356052814717d6012c0348c1101aa316c0168005024e019c5df87490b8208740d887e103d60a7414f8b691e1232ea0acc069028e02945f58c110096035462d802d00ce1d1c3d68e830d2632da0a3c0a500d230440a98159070a1d3c01c8b690272051c61e8049102a2e5a0a3c0a500d2304406a8c5b02b20e143a7803b177e16cc01c814716d1056606a800502a2055c0a98c7702b22efc10e803b013610ac4fd4159809a035462d812700722da42d9804d028f00b403387490fc23d0464f412781aa316c075c5b3005a05440ab806707e61d240ff87e11ece026a06ac00502aa05440ab8383007a10b43dd809b03fe08745df802b01aa2fac0c9874f004631dc022805b00be019c5a18b970e921d1c3b48e0b1c0a3a843f585b1196e32fc66787b081ab00ac02580670e921d1c3b487ad1c0a3a0c2bb8cb70ff22d0c061844708010296034800502a2055c0528385033203ac012802d005600a43a7879301aa026c15087bc81d70664052806901d6049c2bf8385075e1d3c01e8ebf18a1049e03480a501d60e140a3874f007a00e401d8126828f01a4052819901d6051c002815502ae05646ef82a119c232546038be10b4e0a920accbd902b2012c1198066854316fc222423397fe40ac2ed4147800a1e4c03b814702a2055c005804500c6017404d863d043a0fc45d8806717b208cc59940eb83320294034800502a2055c1c580eb0542002c022805d0c7a10ac21d809b03fe087403383f3175234f42ed463d980e18f45f042a181d6066405282a10aff10ec5f0804b0afe10ec223863d967640f43ff42a181d616941c58199014a0e1403482a117aa301c025863d0076079a31ec005085605540a881570046026c0c881ff07e62ea2150c15920560a8402380670bb71d1c3a687ad100e3b942ed42a1965e0a84152c04b1035056604e82a1018617345f0804b0c7903ae03480a5070a1d3c01d80390b4a06640ac80eb16c63b0c21d8b6e81d702941c2874f00d200e401d85a502b2066407587490fc21ebc1528693888e10ec068457f8876301a152c38b054903ae1c2874f007200ec2d2815900ce011c09d80eb088e3b0c150c5190a1e141c28a87851bad066605280690542066401e8039007615fc3b98447024e16942fe81598016054c40188070fc21da43a6839500ce01240ac8b4d102a27920acc69302b1049e0a98bb116ba169c63185cd0bf2200c3b48df9024e223a349c0e9034515fe034819900720a842bf80670096069e0d38b528aff01a40cc803b007200f400782a1014a1d34403857f0d26012c43146938e9a201c3a487e1070a00145ec85db16a618642f48f091dc62fd42e785bd17ee1a4c2ce457f97623b9c5d24199854202941c28069000a05540ab874f0eaa103c21681990ec6019c3a487470fc21eb45068dff17622f640c887ff004601742bf476382aa055c022804b004606445d24199814a0e143a7819903cd1d5605283850e9e01a4002815102ae026c10e81e6854302941c28069000a05440ab8001004a00b4015802908ba1d3c06a842d013607fc10e8ba51d6e1d5478884470afd03565d88b5d0b8208740d8829d03d50296034800502a626143b18025005a00ac01482a101aa115c052815102ae026c10e8ae517610356002815102ae1e4c3fb809b043a2ec45a785bf075a12c45dd80d51796322470c88128ec72a344809031000a05440ab8c6d0856030c04d8b3703fe08740238bb500ce1d8c3894a8d951a115c0028ae588021eea546c45702a627ee1fe89c6920300ec01c803d02a624043a48067009a012c0248b5f17ba2e2c09c8815185d240648087e120622d7c3d78c72930b00140a881571806013422e80670e921d343f08769100e2614506809b13f6398a506c40f085610b46038dff17fd261600281ff043a1c4c5d4445d82a2055c22e480f83fe026a3fbc79302a2055c2bf809b01861ef610e8ce08f2710ac2168c50854314640a8850f0a0e14540ab8eef054231323aac15102ae318c1508bc68aff05440ab8b3305422cb222ec025005a00ac5ff8ba9054310b4120c21d0135071e0128e16814b271c21683fc80d3001401780450afe01a402d8059014a071c12082a1160a2f745be80270ba2019c3a38e0b095e2f9a150c02f00d2016c05280050afe071c12080590542) (ReplayFast.packedGroup 6 0x10ec3368ad300a20f5c2e883b90f7e201c4098ecf15d901fe0618009014a2acc56e8ac7000a2b0c027807f15a6035457083d71cf50356004800515ba030c0528ab31586013c03f8ad3158e3af46ce8acf079639ea03fcac31d7a10ac56382a108762b3c57480d500fe2b8206ac5a507c6206a03fc5b50cf2038403f86388187002475e80050856029456e8ac7061a054418181570032002c022809b03fe087455f80c3078e1eec56783cb07c6009c5698ae10ec21d3c3d68ac304863a0c0ac8ae88187054c3ab40a580123af40618009014a01745698add00b22aec260805b15861774287851509b2011456380050a0e2b5c1e88e771e7a1fbc57487c10f7e2bc43ba88070bce3e443f4822b15961c3c36b856b15ea2bb42b088131526184457040a580122b7475e850f0a0e054c0618ad70ada158c06a8acf07ba271c1fd8403070a054c56e8acf07ba271c2b1815502a2055c30780a5159e2b7475e85070a2a00e455b84b509322a8206ac15502a2055c0a98383007a0296011885302f22202032c5b300c9025e048863880d300ec0f64065806e0352017c36311f1009e01b85b31c090026002806900ca0024013807d024e202a013c06500d2001428c830d0a1e0c0c1c2874f004e00bc02e824302b21144034800900ca009c0178061000a049c33c809703be389c4234097812e0f945044097972604b461c4027870a01943a78009078e00143dd80270096011c463843d165d009e00483c7000a1eec013843d1445009e00483c7000a1eec013843b1445009e0328009078e00143dd80690b6a009c030807f1446119c33c8638804f1464287845100120f1c00287bb070a01943a7809702a2055c215809b03fe009c1f28be71d6e329a013c129170d002604b8065000a01a41868303001219e401383850e9e0fd421e8243087640ac50f4027800a01a40328009020e049c07b8097189a009c017804500ce1d1c3d680a500b62f74741843f18fd029628780f70a0e146428a800500d201940048127189a009c5888097020e00bc02280670e921da46be8eef0e8e1eb40a38c7f0e722c02013c00502a2055c21580c301362cdc10e804701d62ed2004c5190a1e009c225802701ee001403480090b6a186433480a502a60e2c09d40a59c723132013c009012e01940348005070a1d3c75281bd004e071c052814118ad02961c2874f02ae05540118191014a00b403387470f5a3a0c22381a6814b02945ec41c7809605045f34027870a01943a780270096011c597402786060e14032874f061a090c04b815702aa06f4011819100fe002403480051d4a009c33481c716662f6411686111169071e0c88069000a3a941c280650e9e025c01680670e921d1c3f087ad014a071c2078f5d072634f47c641c780d200140ccc5b50c7102960a88157174a066405283f2837b002403480051d4a0e14032874f012e0c340a8830302ae0114030805d048605648158027043a077c04d840f038e00b403387490e8e1f843d68811072615dc0de857917e5071e5c3812d1855056600b85e3070a16d40ac4027834e009c6288f63005a40f20d3c15102ae2f1c631802b07e6019c0ff874901361f847af402782a2055c01381ff0136103c0cc8e831e261dba0cccba517b200ac12a8f5c804f3adc5d283f317b1002621b8065012e03dc01780090332011400280690b6a2c4401380670e8e1eb4795805b17ba3a0c4608c7e828f051c0174009808a0064636874f00c201740044199881e00bc15e819882b31864334866702b216720ccc02f008a03dc5888027161903de03480f7004e06643a981df1121066607b802b033205045dd4199800a01a403280f7020e0ebc0a8815702a6087404d842d02770fec4e34107805600b40a88157024e22845d8842b048103de026806500d200140a8815701ee041c09d81270856030c04d81ff043a019c3a38e0b0f060fcc5998ea118c504ee59f810781ee001403485b50c3219a431c80910c7503de017800500d20ebc45b80f7020e016402d804d00ce1d1c705804d1d2a0edc5be84c117cd041e2da86190cd21464287810681ef013403387471c161eb404b8069027603dc70b85770baa2c8c7c781d30f0504ee017805b027503de1d780f720563e4209dce950275051e00b80190b6a0c3418186190cd2177c2ce81590cce051c21f885082b3143c18183090a2a1afc38a86df0d39051e28c850f034e199a04bc005012e051a06ac3931b7e381204bc159180e001403280971806035402680690b6a30341fd8199005e2c1c0138f5700ce0e5c60c874b1846186433485df0f9e071c61485610c72103c22d41c78a32143c38781a7817a11320ccc00500ca025c60180d5009a05440ab845d085a026c0ff821d1752019c3a487691d3a38120acc00500ca025c60180d500d2049c5ff8c0d005a300c026895b00cd051e03280971806035445b412787ee278a06ac3c7079e0f545b94097981a025c03080d4812f0e14032874f00d200140aa8157005e008c752809681ab04bc5c040a5881e203a04bc19103c6303460f873680cb002c017803d012e2ffc032800b005e00e404b8b5500762ea401e8bff00d202940ec8bfd1e863032052c097001600bc01e8bff00762ea42d9803916aa00945ea804b00ce1d243f08f811819025e005802f0072009403480a5012e))) (q (ReplayFast.packedGroup 6 0x164c0fe87388e6f14f4212401380261cda50fc53708c51a9e3538a1e95cb101404884671bd52b2e1a982a0930b0cf419d89de911f02cc41940db81b62b2a12ac559069a09523abcdb10e011a6e0e281ea858b26143ab42878a6e0592120c2e103823a1c120421586b6203c7fd811e81b708cc195888f06b6156c0b982c5104220cc6fa81510de6036c1898071042a057c7fd8de081b7036c34d828695c303fc0b540bd817a091a3fccd9f1c1d1dbe2ac87f88e9715543b7442b86621d2a049c5370662024c215470d86861c3256bc5551cfd1a5e06d869695a70c6c3804acf9b6a2b1a246c48d0a351a662f68698894703a4251473583de0c7439a4acb86563c923ffc27705a21ffa563c31f0e051de62e081ec841f1de439a828f041d2b0e27b870093c70cac1a6837185d20dc2303c9e3140906a60d482228c03181c3004abf8c1a07aa15fc2d1057d1a7627f8ea28923124434e4abb8d4a149c0748fbc956f0d247e5470d8a861c32559c6a10ff92a360828a8c90770cdc19e8a608407080c41d4a9586920b741b745e38bc6167238ac7290e292a4e32f9002847b0b7470d4071847a01c2546c3430d7639141fb4285850a296e3538e3694471aac3784a1f8d561672506c389070612ca01dc03b00720a9a504c60f03d927ee155803f0551279632f900893c7189c54c4985820a04044ec495b8732372249ec5bd0c7524ee478871f127907260ca8193048902e605c81c89203102c72642139cca084a3e7c5c10c751c3635d870c8f4f121c29a839909651e0e088810b0045072612381f70392008a39cc6f50e71187e29a8ddc80e301c430f477d8e3e277a3bbc539065e1e0a0d5c32f01e206aa3b9c5591b461f3a357c451089e102c7d846598d760fdc2728485020a133227dc6af0ee50ab6030811e850303d43b982ad05021962210c2110eee1df427d87a708411b3638d86cc836f06b415441b5836e06d47e84891869e2242463c729101d230629a842e916f1ab4354864a916b156480448a18c1a1a3a44cc46b0f811d6e0f7875a91231cac38b425783e6095c110488f869a0dc2431c5eb0ccd214605d8eec8d1711943454755891a1b043548754908f17bc377483d879a341a410c17300b2366240dc32d01e2024c0af4815904620c41fb445589fe140c22a46018c021672409c3bd0aa2112a407c6c90465202e2728da08fff040415f47f981fe05ca36bc5370dad1ae629484170e011ade35b86b91b21026604c87f78a723b5a3f7ced909b11fae18d86fe8fd3196c38c47cf817636623e0c60b08011efe31a82228c4307e431041ab83560a9a38bc65b0e2d1ef62ab90088f670ef422747b18ab2197c05f90088f5f065c13f41cb839636ca3c9c4191ac11e1e27f8fbe8e9702643a547858e4a12b205dc0bb1cb91c5e2ab8716817302f405c478381e240321cdc39b08651dd607680f100451dce1978e4e8edf405c0b947638c221bb23abca5b020626d23aac2810d391d4e49b893b0b391d3e3638df08c43102c310427f84fe008a3a5c53902cd1d1e39281c68e730a0418943f987060e141fc47378036047a0fec07103f91c3e2ad835b0e311b5e07a8166886f14dc21b46cd8d920482362c09d1b311a4e3228df48cdb1dec7fa445d865e1172334c1ad03d919660d6859c8ca71b0c366859c8c97194432b859c8c7b0cbc0b141a5834a07b226ec3bd09b9176e32986590b39041e1e6810681c30fbc07045d58ba63a22039c15100e516c62d98f448aff17447a74579809e3d4a071c6af01c50ede20283b6854b0d3415242498a7a09222b5c5cd1d1115862d189e8818716c40614531863e2a5228cc04b1ec9145601b8f3a8a1f013c74744278a8e109a1fbc34307ed0bee2a582fa837b155c0de4507806e3d7225dc5271f9912ae1f28e92806b00d4784449986463f7a231c3311b25117629b8f9c82ef15640bb41278b82049a22dc063104110fe0218e5e886f058c0b2806b1b9510ae079816681c709f407a80e2884f0d1c38443f78a863e621fac6c30d9a40820bbc357017e05da1dbcef308610e5e136860d028d0c3632e87251be9045608a8efa85f714c4231856a857b02cc06542a584d20dca150c55904ab02cc6cc424989c63682120c35119c908ce2ad835b0e29071e32d8df4837f36644e341bd8cca1b1438841b180b6392a0d3c04109560eaa0ccc53902c905663628e9e828f069417381ec82770d6c7784127807608740d841078ba21694731802d100620043f08e0b072a139473840f78c26192a075c04b1dc903862d28dbb1d25035629a84051c99030e14b81a2814b1184734407f857206fa028c4270c710016052800501a100260ff8250800b0294004830d060601441248e5b0012001457080a50606014480c80c315ba3af40a983af07ae01fc01e878680ff05540ab8153004636544e34005800a0294186830300a20924336861900123af4215819880a302940048add1d7a00140a9807f00a219e40e98d9d159e035421d8ad307961d5a06ac1d91d7a2acc56385190a1e2ba4118883d08aa2b2c6ce8acf15ba0bec28383090a2a0e143a780390dbe2adc25a82a715da12643d9405180fe00240528add1d7a0014570805115d2173406a8ad3070a1d3c1508039159e3b5455b40d58a32143c7f0405180122b8475e8005085602945598add0c32) (q (ReplayFast.packedGroup 6 0x30455842199caa2b542e986f50de6085c40087ad1c663b3457982b31609085e2d2818f8ba617da051c3db0bfa0f6c0268e5280ff04fc15c4043857201fc051804300aa04e406b86bd031e085c2d181451955085e1ed8235100e05143a684491b1201645a04043827212c4021418f8bea07ac0c785a90b42168c5948cc7042e10b42c6418f857201fc05186bd07b6395a021c3af0b8e010c2fa83ad1eda11dc2004139828a04e45b340a380fe2b142ff8ade80ff16a42e585c7070617d40f582b90dee145c188850d060a1414379830b0322028c5628ad5031e1a642f482cd15e62bac15d8adf1da6086403f8a6311be2b9c2d086131a9e200c3fe86b50782297210cc267108a04f455c40a38b5217d40f5821b0bda2f7c63e804b043201fc2c6867f085a31bc0518b128bdb086c15c85f503d6171c1c186f70a2e0c44286850503221a642f6807f0cfa1bba2f6cbf11a4e329402583ef1039086e15c85e10b5214342e381910706141437b851706221a642d085cb0bda086c35ec14517d117b60a28cac8bc30ae42bdc14518e9086e10d8e9a85732b340a08c3a825f012c7b5405580aa2b345c2812f187501562f08055057204b45aa407f8dee01fa261cc7518b232a42f485a8857307745718ac5157a39e43d688010ee21f9c15d85d30bee15ec35e84c315bd01fe10c87ce80ab17840ee805500fe2b8c5628abd15e6174c75585ed0f5a16a44008ad11bee2b7a03fcb4f00fe17b4488407f870a1bdc37a81910b5216742cf85c505722d742e9804b00fe17ec5c48ba1172a2bb44014b5d825a2e623a4c74919422bb63f084aa85730ae462e82cb87ca328215cc3ef07ce316202ac5e103ba0c2c18282cb057216a45a6805515da2d745718ac51e1a2b425aec12d15db1bd43798b9917462e345c48aed0da212f41dd8e851bb10ae615c8ac5169f04b45bf42b98572179c5798911825a2e8a15cc0550bc207745a782b9157a2e645c683db1ca624425acce0b1d952d560a28b94969f172c76687ad100207745a78c79190237bc56a8b5387de31d25a7c5cb1d9a1eb440081dd12222d3c096890795c60f5c4834b4f8bfa04b45714911957a2e645cf83db1bdd241e65088d387b62b7a2f0c1eb0c0606441858305059607ac2dd85e10dee1bd42d4859d070a2d34308850d0a260e14270830b060a0b2c37988d3120e244435d8c4b17f20ae45d14b4d969a2b7c63a83cf18b12d365a68ad107b2313a5a6c3cb07ca2b522f0c6f70dea143437985e10da2407c2ce4b2d965a31641ef8c8a969317ac2fb4b2d87c60fa46294b09929a2c240bf817912fd2c264e0818512a52c1e36584d6879b2c1c1e683d718b12c1e63a83e3189d2c162f684d50da116a637b86f503220e0c2e3859c872316a424b841307212bd67448f0b198d2bb62e885d317bd17ae2d285a318cd177e195815e8773177c2f581e686e70f2420985ab077200041c9426b865209ac1b94a8d82e6271a38ac34f0e29240e2028dda916f22dc4818d148f5f1b643d7813f02863492481cd7307ca361245bc8b71a4a0f3c6bd48b787960f6468247af8dba1b6467986dd0db205046b545dd8bba38a203cc419006201e475c476b86b605ca3a5cced079633ba143c32b050d19be29a84b28cc7347469286f91a4118ae1a6874a8c4309dc546446988d237ea30dc4bb0d4a3f4a0b5c34702d5038e19780e2818700cc06142a586520a92248c6630c41112602b876a878b0d0c7cd411b80b2046a16cc0611fd50b1e27984ef14c901a61738068834b02cc068406980d209b40d240dd830e255a034c0690cea19bc23980d301a202cc05780ab088e112416c808708ba023c57a81eb0cd23e2c1d680dd07fa0e244e382c716910b664a682d916590b1e48186cf09ad037613e8651116e194c3258491004501a6139847301a202ac05780b501a62d3c1c28069065e021c04782ab0f5e1ab436f8e410d12100c30d858d15da2d3432083c500461bdc24780dd03d62c141638a1480d311cc06880ab01a62d3c584867700d2026c3158631085a100c58381ea969f11cc069844f015602bc059872f169e19dc5a9808f12992d4e7238aed16a618f43ba85890b2a19025a9c06901352d3e2398b08969b2bb43ba803a95ff0e140c98afe96932c445748b4799f20f7c68d494b830e252a5a1c2a9102e0a9a59fc3230dfd24864d883f71389240e490890709c6240a490c4e709da248259dc5c307592cde22d844e9667154426c4b318be2167258accf9162a346a597c5110a0612da58fc191163d2cb67c581ea876b12fc1da4b2b8a1a145c2254b0783262c1a36bc32f0dad2c9e1f38d74834b18340d24b238eea058a588cb111af20f3c6c14b1f832a088258dcb1119f22c561e68d0896230f6c1f38d6e961b3aec3764b098c1a1a22219cf6d08652c1e1c285f108b61d542ce4b0583d61a242c68dce9603188c0024aff8be2408253bc4ef09d229da57ec32f01e200f40af45878b0e3dca155c32f0f5e0aac15481910ee92bee13980d095eb064476441e38322078a01dc03b01352bc6045802295db162c5d6458d8b06163238cc2f50e311e4e3c98d6883c7064c0f14ae99afe361c1ed8d16929b06040c4818712990e962df83a4942b0cbc0a8827f9b5a09fc1894a1394260e3450a40998c6a119404c4199811e06620fec32f02a2) (ReplayFast.packedGroup 6 0x1e601a800300120744616814518b100d6001803f001207440c880fc8063000c01f800903a2064401885c500f100c6001800903a2074c0c88031006a04c42f880a30b52167c0c781bb0bf2200c3f08127185a04b45c441bb98ba2e640168413009217920c7c45708062c32098c003007e00240e885e0824f00b47914035800600fc00481d1032200d407ec5c700f3028c2f0403580f200c4001800903a203f42e081af035a310c6308cc715ea200c3f085d5006a04b42498b6d1ca22e7207ec0790062000c01f80090dee06440518c83189e3c2c016899b10062c4c3f08dff081e03f463e40a38dee1bd41c28b3080f300fc00481d30dee1bd40c88c79196a0e142f880a28063000c01f800903a2074c37b86f50322172c2d4803100f231e465a8385014717042ce40798012074c0e781d1007e000c2e585a9032200c403c84570dee1bd417e83050b9e173405181270b8216741c28c3107fa3204486866b0961049e66385fd10061f842558ca4814700fc00481cf0dee145c188850d0a0a06446028c25182e0e142e08698806300c403ccc2d18ba313c2e78c69025a2e2426a8042806315dc01684131e29000e01f800903a2074c37b86f503222b8c56a83850be216a42ce859f0b8217145738acd15de17f440187e115a20dec56f83911d022b640018031156210ec57585cd15b2191430987fd0d222bcc03c81cd02622af203cc30f060a3fc201fc00903a6028c57185d1024e2b7c2fe88011c1600fc56885a90bde2bcc25f8e0c807f00240518adf024e074c57185d1039e074456685fd1002382c2578abd00be0ebc282851303220e2c0c78ed507fe2ae401f81bb0b8217145738aef0966125c54780790de106ee051800903a62b8c2e88adf03a22b3476a8ab9007e063c56c83af07160ffc2d28127039e17f44008e0b095e2af402f88030fc20df437b86f50de606440ed81bb15ce01e44868a97121238942ce8aeb038a17bc3098a590d6e2bca03ccadf15c6174456485fd1002382c2578abd1daa2ae406b8ad9075e0e2c1ff85a505fa0c143398aeb1d4201e455a8ab100d6008c7d4836111cd06ee33d81ba83b72b3456486f70dea0bf4182836f15ee0d8c47388470b3906ee37b87cf0c7208742078ab1006222e20c7c00903a6028c57185a5024e17442bf899b1006200455887e11c160dcc0c785c115cd063e2e886f71d960dcc0008ae7117208743a841278012074c48380a38012074c05181d101ef086461f4057805a3daa021c6f50de617bc16486d080130024014cac502822fa2004c21b0052002456a804300a70f5c56f40438052086c0c7880100122b5402b8b58801300a402181db1592086c0c788010f5a3b1c55a84470436174c014804303b62b240c788010f5a3b1c55a81bb05661bd43798aeb1d06014c55e8009160a2bca004c02915d6002457b804303b62b240c788010f5a3a0c000822f04360c3c182824503c220442e981df0de61acc38386e701ee28b40938ae70d1a16dc56840098086076c0148ac9031e20043d68e83000208bc17381e115be20143c488030fc21b845778e8115a2002421f41e18052010c0ed821b05ce2b7c1e3830f05fa0f8c1f48ad115b2171c2228ee9087d06ee0dd8e91045e10b456a418f843617f4014818f15a2086c2e983c70bee168457381e1053b2b6410bc3e915bd063e10b821a8053086c014818f07b6012c26f418f80521eb4400876d0fc2086c021818f053a0e2c2bd8c8b09860fb46f7418f831e0a7614e86f5053e171435884930b7617562d283e71d2d16ee62c857b87de20620c7c18f0b4217f41e383ef03c2329214ec5d3169103f610e86408053012c10d804303b600a41f783e707b603f211acc091d8e3a0c64b8c6f088e2cf207ecc0f1d06130a014c21b008600a407e829d103103f601681268053086c0148235100e1d3414e802d01f90a76025804303b6086c014829d10023a0c7638c65166a111c78e8c4e846b17ac11a429d8ba6300401685a5024e30842fd85a510061f8474b803509262d5c01f829d01f6035c0948b82824f169437a829f0b8a1ac424983951b7208d2014c04303b600a40a08c0e8053012c10d85d30086077c741857b024e0a7c14e8ccd16e2168c014812f825e17e2093c04b1d063b1c5a585c70706174c76686f70a2e0c4428685050322178c668869919023c3c5578b25024e330c2ea88011c1617740828b9f00b216ea2f1c04b1d063b1c5a585a90d6639e42f98b9f00ba16ec7bd8b248b77012c093806b1986377c2ea80d7100e2dc43a6802900cd15ee10d85fd0436012c72985a90bce17a47638b39190a39e45c68f0f00b2012c5578067162600a40358f9316c10b2e2f48c7885730b2c571421b8086077c02acae302823282021c2b90086086c02a8219828a328202ac603032216ec02a81dd04360ae437b86f50b52167410c857a89630dbc70a8c86843308641e7860d0c22243210cc21918d2300417e83050db218441b78c6b169a385210cc21917b5086e02182b903222b8c0ee85bb0c0616a402a86f70dea167410d8af3169a2b2417e83050db218441b78e1515ed086e5628219860a0c2c35982bb059a183447040558dee1bd41c285e280870ae402a85f503d6010c03f8ac515a2395456a8219009e086c55a442d888e2baa10dc5d3043610f456c421b9336))))) (q (q (q (ReplayFast.packedGroup 6 0x9341bc836f00060e0c2d583870b920e24165807919c208cc01b902880f30b2c00183df070a2f3403c8bbc85970044001830f049a0bf411086f70dea2f046478209082627dc4ff889f07921a24165859c871300442828517085e000c187824d05fa088437b86f50b9616741c48bc1191e0824209889e8713064c2e98b2d17c6104c47f43878dc20dba1c2c5ab006e082479c4383992632d41ef86e1002232d400186f70dea172466383830b96174c2ce819317e10e0e0018bc5006e015c65243798dca0dba105c20b16050dbe1b78cb086e7170c051436f82822bda1b6cebb0a1a0c14546413b8276135422741a7886a069c6fe4007840e001a042c011010a2bc21b1c011010e3a2a1aaca7714f2139453f42d78fae1f1a164c555043509ae1a6826a8573023410f42a389020a8a159c71d1fb9096e12d8218848f02d412342a38c161a3214fc60d0d1908ce0018ce1041230220edc30f046501f61e983ed19e900fe293848501d2186a008c29f00fa076c01f8011138d0a7e239807c848b169401b8f4c843702c410d42418eae3fa211dc7270ae108ce001822080fb08ec03e41d18a72074210cc32b06d90856058883283c30f6c67b41df8ab608543b541dd86b63fea0e9c08d019d07460478430839f09d47e741cd811e1b5a098c26f1f49048e29c8ff281f70c7c6d484ba81f30d347f1407d80222432018c34d1efd00be39787528043153c299856e80330ca4759401187060e14008802f0c1a0064008813f00f9006607c8383070a004401786e505d222dc00c88f90e42251a00cc3850706004401786e505c21b74010801903c208cc08f803111c20404082887e806300c400883850706350c1e78d4081f316242c7829f039d01f60188011070a0e0c6b383cf1ac500c6018829f0b2a163c2c4859909e61d4a018c38507060044306802f96220f641f783e51ae10046018801100fa1a04017838507060acc1e583d719f501f60088031053e01f407d894103c203e432d892d070a008400c83831bea12b444288db0246042466d83cb19b103ee1c28383116e0044018813101f60f2c1eb8cfb0cf219c467e8cff0df21c1c68086d51a0504c61c28383116e0044018802f0cf219c43318d1f0daa1c1c69140fb870a0e0c67a83e31a1619e43388d0d1a1e1be43838d110daa344a07cc02f0cf2198c36a812080fb13cc008860d005d00c60e68244805f0e141c18b1480230e141c1801100fa2c6c68d86df0daa22dc69183851a1216542c7802100320b2449984c719ba03e40188d1f0cce0974017811e81f3008400c823306aa048a03ec3850706004415c83cb07c6342c36f88b7053e15940e84011853e16542c785890b320d8c00884e70ea50046008807d0022091422b836305720a7c49385950b1218e468e8d210b1e16641c18389097212cc06f851d0a6e1d4c48d885b0a7a106437c86fb026101f60ef892680230ae41c68011123500be05a8240802301f469082b9093a33542498383070a2c6c68d8363097a008400881d3116e03ec2c7859905ce33c437586d104fa03e40ee82a319d22a5401740f980420044154832f01f1074e03e8d210572127466a849b092a0e3c249858f07060e1458d8d1b0b5e0d8c68483b30762091422b8adb053e16541bc871b0dca1b6410c8d230d2213140e88df30fe21e841b7828903a6338c0c68f5b06e61d846d387fb0cce185c68f41d383ba074c6748ce7057638cc3b8879b06c20b5a1b9c58906f206347ad87610ff6185c30a8d1f1b6e34721b7c021002203ea0e7c595039d01f615c8d21093a0e341c1838500fa2d3448d8cd50926008400885571b4614e407c436385720d8c122836f08ce249c1c6891a86df16241b18383070a2c6c68d85950712077c25984ff0c7224cc26b86d90cc50d8e4998589070a0ae41e583e31a1634442ca838307120d8c0ef84b309fe135c31c87af0df234321b1c2b9092e249a164c38507123cd215cc5890b1e0a7c2ca85990ea60e0c2798cf883c3154c0f042b399ea0f8c685429f853e11c40e6429f88e209161c28383048a33e468483c91a2d09161c28383048a0f541f08d6e848b0e141c18d75079e35fa03ec385070601f456e423b870a0e0c23683fa84370d5c6cc41cd839a0e141c1821a843b0f9c41e421b843633d41e88cf684370f741e58d06839b0f940e64219870a0e0c3a58cf083c30e141c48e9883bf14d450641db870a0e1c2ac80b3089907462ca858f0b12073e2cc8752839b0e141c183eb07b235b20ddc50f0afa18a2033c04707da019a0dcc0b3138d06be026802b0371063e195843682731a2411189f88263056c3ac8568825f00dc1ca412d8ada1cca093c5d3025d03f62b58c8080f30e443f088031d11015e7408db91bed00fe30583f8806b1bdc379823b10c500c63838946805b0a844e340099c262b641ed8c6e800700240e98003005a17c42d4803105720f9c1f18ade80632b4462e83ef18b100b6001803f0012074c56a8b5318f1000e01f800903a2000c2f081910012028c0d681af0b8a01e401a8031000607440e980fd024e015c00481d303a2000c0c880a30b8a00d403c81af035a03f40168cbd173201243a4806680af04fc5c2804900ae3b0c21d8c46824f30d40968b9081fb141428984b3024e03f461f4127805a03f46248c3b1e323a0207ece510271) (q (ReplayFast.packedGroup 6 0x1540338193009201e405185bf194a000c5de804515be10ec0158ca91eb617346ea8d4e80f3234c63a404987de0f5c56a83ef0092011421d8aea8093064c05185bf07de2b9c2e683ef00aa019c34f800306160bf415485a30c260114560843d05262ad46a7880310021da440881a1033e193455881ff159210a4342804880cf019c0c983ef07b60f9c6558c7506e63162033c19315be2bbc1eb83e315aa0dcc5684065805217d4003800303d1015661d83ef1599014e61d8293195501366418293186101264f58627149100a6014836f009a001c02981d700921b7c5774049958a000c5608acd0dee1bd417e830506161a7c14982a900921b64579404980221acc15d82cd11860122029c00700fd0136026802880a300440f18600809b1bd400386f70022078c024404b8006012c5d78bcd052a2d42025cb7505260a5c5ad40498c063ad2023c003179e0a445bb402d800607b2014c00701ee2b8a012c02300d606fa003c37900aa00940038379024d001e012824d000e0dbc00186db009200a45608af315aa169c2e780471cc62b7c40084bf1c163832014c007004a093402480290059012618783051ba201e2023c05315a900a61f783db18e90096003837906de00a40238bd715921b6c0128c25061e14341828513181e0fbc4f488011c161764602845b09b637441608dc6808f000c0d981e680530dbc0038047004a1a1437080290092012c2e983ef07b600ac1f38c7518b210ec654804d0a3210f45a0404d8eda1eb43b488011c0a353c0ff820d1949012e2e9836f0d0a1bdc5778adf07ae0f8c56a8ad100961da44018d4f15ce16fc028404b81862ae402083f115ce06840638ab08093174c28683050bf6200c40387690e9a01240df8a8d00b22bbc0618ab901ae112421e8ad48093012c7b7402983aa00a2023c003177a000c0a08ac0804b1b84023400983e21894561879c800f01241b78379000e002401285170a1a06e4228404986f201146478ca107d62b8a012c0491826302401280491812304c0018bab0b4e2f5c2e986450bf6201c3a688010f5a200c3b48c1300062eac2d38bd715522b2401580eb00ce1c4c17981a28093143428286f306d619d409640478006169c2d18bcc808b0a741f683ef19150026003837906de01140048675006900262868305182630240048025037d00262868305088e3e2c00482c1151901161bc800703aa2cac0018bab031a306c60985cd0b4e3024022819301463cbc56488030ed2011c01581a31802170c2df8c21182e1a24309890b1565011e0018bab0b4e00dc7a68413182e16f461080e1181d01160ea8c13181200961f68ac88013304c60483d31809001e022837906de000c0038049008e00246708bc1178a2b045db804d115a009477e400980ca00242fe880310021da47058713000200ac7658ad480cb323c65a8ae318f216b41ea81ae808f093402386f70b7e18ec3358b2a8093093402380030dee01242df87bb0c7619ac0328ce115822edc5818f1f179101961038b1d156238bc5894049849a000c032813900922f1465a8e2f18f9012609c80bf007a000c1048bc1176e013477e4007808a0de41b780030092001c09c809b1782082465a413980062b041048ae6813709341b78379008a0124003806507da06e406840658466324a003c003000e01946708ad90b4e00ac3898769100617dc2e782ca80cb001c12680470092019409385f100c6088411582171c39019612683ed13f2387c3444007800e01240018bc1196a2b8c2d6802b1c0a1d843b287ad101a1e24128822b0136103c7538cb9088e17a45a281bb00c9026e008803d049a011c17e83a9074e162c2c18139168a01740358437013504e6115822d00cb2fb40318220800f012412680470a2e141421a80bf000e323c65a8b1d082e27fc44e8688800f012400380bf049a000c03283ed042d02fe00180bf04162f1205fc209040e2c82032c89d0271001e1d7824d0006338456c8b171ef2001c3b0822b0f5a01945f1807980c617c41104065809608d2024c24d008e000c37b86f50b7e18ec3208aff03cd011e001830f05fa087c3dd81da808b0de400180651782323c62e85b300f207fc57183e107e606bc02280470092012c63c8b4517322fb4160822880f30de40328c5d191e01e41ee8ca080f30de40328c5d00062f0464780790dee02fc1008641081e1ed4283420186f232840018bc10b6600dc55685050de6144c2de8631203a32f474084970f7214545458a910e7e08041028fdd0346208c147879d06860b8452b40bf99421bdc28285130c7624f480e8cbd092e2a3a032c07906de000c37b80bf19c2314c01b8065192e17341c18b2d048a103c32085bd1932015c645438380063384629803703fe1c4c3b48803165a3b0a032cc530006338437b866b15b20f9c03281ff0b0a24f42078c990a0e1f84401856105971b6c64d406587ce19ac0018ce1006e1bdc0328713081e1d9c31c87b70b7a32642558c8a817f02fc1ef802d860a00b2110c2e11b9d049e126800303cd02fe0018bb30b4e02fc5ed8ad107da00ac09340bf95a2000c5d9850d060a0fb47178c4f08b6271c0df9013017e371a03cc37906de000c03c82210dc21722110cc5d165a00440018bb318c20824187824d05fa088437b86f513f2226c34483b90b3901e62828517085e) (ReplayFast.packedGroup 6 0x20fc46b8881066e09dc058820911760d9c0f787a90f561e74412814d029e30745e98ba700121a8c350819b0369085e13b8aba841b08340f2860d005e07fc105420d8dc6064c0c881e68417062449b4209914a093c45d41e381fe132a058c193032a0d5c05841d7862e0c644494197917e22a412788f4805f065c0c881e305ea00bc17282a9104e082a017c1e3069200bc0dd88dc805f075c01781e306960d3c19a81bb128622fc09b814b1152233413b831f0b2e16442c5859b03de1e9441782090ea506ee17481ba8413148c38e8b3e83af078c1a682e903ca1834443402f83ae060401741d783ae00bc29181e306960d241a7834d066a064c0c8885f10d2222c4368865064614fc38e827703de221c106882305661c0443b8623042e1c2c41a873517a2082461342178c8a1a2a106c8310f3a1c2c613822f17f5075e0f1834d0e5e221c39788a90e5e233439781e3069e1a944a189250e5e078c1a488dd0296078c397871b069622fc13b8323066a0c1418181ef0e6a1e7441a882307ee075c06a892e805f04dc2cb85910b16166c0178f9684170b8c0f242059152189c48c41e38aea38f41b481e2816302c41214203832a065c1948b1f16020c4a100c2010312061c426420190a6061447841379fca07fa09ac135026e05040a18cd2826b0804678813519a9080609f81331a7507fe1588fb910ae061447a41f18b2e162c6c783310c722c7a0f4c193032e3b020ebc8a91fba24620eac2e10ec506fe38f8942837718340f241b989ae136435980ff1c8506ce13b82be80b301640308de2814b15441de80a4825b149c3cf411b8e4e1534363811b1f9215cc280812c835f0ac40bbca5f02ee062452941a381663bb20d0c54d0475067e1278e0e831f1ca47cb417784aa26dc7f2818114bd04f61a5813c802302a400841598ab205166cc8821009104f6174825a8273123c08684da802b006c00a809a825f0ef4599412d8876135a093c4b70c8612ca08dc5530e21041e3328661004503f676c8e6c81ef01ac01c801081d73664070c2f502c9030e34a84a90d6102561ce8095086102fe242853d099500460088d9a817700440c740b9802218aa051c0111645026e00882aa80ff004413f407980222852033c0110ee9019600886a680c700443c1405f8022214202bc01101710156008828080a70044357404d8022192a025c011017501260088436808f00440ac404580220fd2021c0111c9100de00885da806b004432940338022405a016c011204100ae0088dca805300447e140278022046a012c0111c69008e008859c800f00440114003890a149c30d4001804e01940c980290bea001c00080a30b861bb4000804506d90006008802b004e01140328193005217d400380030dee145c37a850d0a0a144c0008eef0ba2009401685ef0b3a167c73188011c1639c4560402d80062ebc3768817027a2d42012c003097a12fc2608bcf00862dea000c011000e00a40328027008a064c00186f70dea0bf428686f30616144c2d380010b86205c2ce82a70b9617bc2fd84d710061da40128a471482068c0e28033145e1aec5bb4025802200a42d3800700ca011437a86f70326009c00085c30b3a205c2f7802b004a0ed4618829116c100960238c4a80030044014800700ca009c0c985f50dee1bd400085bf0b3a17bc3764001800e00a42d38065005601142fa8025188631f466385d11cc60a4c40188010ed2382c37681a3095e00045ce83bb097a010a012c011000e00a42d380650056009c02281930a1a0c14016804d009617447318041100620043b48e0b034212bc01a8b0b170a017c06b8024806b0a4c0a28aee805b0044001830b05fa001c15480290b4e019402281930bea1bdc37a86ed0bde1674016819f13ce1da40ed8267100600d473180fc805b0114015802706de189c51e8a4507421cb451f84ef148500ae01380450052001c0018bbd1876169c0168c751cc6200c3b48df916ce205c6558f5b00562b7a016c02900062ef40038c3b1556009c0228065032617d417e86f30616028c22d85bf0b8632941548cab00a6291c37d86ed0d9e1acc75d8dc7145e2e540bb825706860ad44d489e70406109a013c04500ca064c0148007005a316402a80a31e2e000c5de80370b4e1f843b48507004e068c024805280ab000c5de85a70dea31d42d88e630512014c40187e10ed204bc283802709261ac4024c5bd0c4e3292016c0450052001c1b7802d0092015402b8c2c80ab01546188107159901562d38f9500c6041c6418055006e169c37a87e10ed204bc28380270346124c14486b10b7a189c63e40638b4e1bd456a8aef0b62398c14488030fc21da40978507004e124c35885bd0c4e2b9a02ac80313d21b4c642404980062ebc09f8ac0805b001c0168003175e0514560402d80ca0114014800706de00b40c980a30092167c2fe88030fc21da402a8057006e0e4c013840f0c4e07fc2c2814515cd015e0a28ad080ab018c22d85f104be373c289901b138d01262cf8c2d006e012433e86850cea310c61a8c47082617347a64049806e167c01a8c470b9a015c7718f4d1892200c2de87691886189c013402d805217d4003802c808b01940148007008a01241f783e315a101261e68b2d0876015403385a300062ef462c8ca9006e173479b8f5a808b0dbc003802900ca))) (q (ReplayFast.packedGroup 6 0x128416b8422839307fc3c5819911e60cbc38f803f119504ce14a81330a860dec1c08527053904ce1bd8c54817f0a5415a8adb0a3e0dec1c0837d025204cc0e480be857315640598f04856b147c2a1837b07020a7614181df0fa60a72155c72f01f10a9e28f837b0702177c06f871d09423b442b44295825a07fc1538883111a062414a40db81f2036a153c1ff054e223c49f42a78312223c12a88fc853b0494250429786560d34114429591122244439429384ea3712148c88d11222222147c89112610a0e1c0837f0a861e82140c5270941055e1c0837d02ad09fe29481de84e3150c0ef425f84aa21e212dc37b06fe14a420d8fdc83ff3f940ff8fb911ed08fe0a4814b044f213c12a884283bf0e041be81de840b02a4013812284071b3c0c5420186f60e0425d86a5093d07fe1588fb903fd055e0ab84c883ff061442c41f18a8e1e820f4cf490941077e0ab87dd0995076e41587c9084507263ee87d5094106562a785330ae104b62a2814b07020dfc272812d0329070e1c0837d0d7613420d0c3bd1d5a204a0cac7dd0329065e1c0837f0a521e844118fdd115506561c0837d0206132a0c9c5551f6506462ab87e882b3046429b8151077a05620c5c1190aa214dc0a8848709ae39b40acc3c300023934205840d0011055e1bf83810f3d05163058475080504de02e881e8257025c7908074820f153c029817280af0cc40b240098012015a07bc00902b102ee00481568023002400840b9801203da058c009020d028e0048144812f00241b1408580120212033c0090175019600480b880c70024051405f8012019a02ac00900c9014e0048062809f002402f404d80120152025c00900a50126004804c808f00240e440458012012a021c009009100de0048046806b002402240338012010a017c009006d00b60048034805700240194029801200b2013c0090055008e0048028803b002401340178012008a003c0070013007404b8009005e013c0ca8191040602c40cb8193026d00260278195003a06441018009012e00bc0c5888f0aba013c0e1812b11ea013c00b88e309e6357a0c5c04f032215740178193111e1ccc09bc60d03cd007e363870e802f013c0c981910c1e079a004c097003a04dc0178017003e23c4004871b03be070a004c04f032a06441018008812f062c238801d012e062c29981a083170074017818a837f196c3464097803a025c0df802f08de062a0dfc097003a00bc396818a812f013c04b801c8317062c13841bb88ee034a04bc1f1005e06fc09588f4805f013c01781bb03e1007600e81ff009e00bc19481bb012d0076027819303220074017834d03d20ca415281db012e19dc0f3418b831222040bf8270829f0cbc0cc404f84e6013c0c5826f0e3615cc0a7418b809e11c4137814f8b2e16442c5859b047e1d4a027c18b009e09bc13985970b16099431d825705f60802053c08f0a72156405980ea809f09cc0c5826f029e013c7d6825b11e9013e2cb85910b16064c0ca819102d202cc0ba888f0542199c17a8639009e08140468226809f354c69c8d8d009e175c11b80a6829f09bc0a7425788ce023c3fb418b84de09cc47a82730316095c12dc5970b22162c2cd888703061d4a12bc2730e4e097a0c5c5970b2205d4447818b0e65053e132814f049a096c12e825684e321c40c088f084bf04dc399425b912a213403d88e884af22c444a88e903de0c8c3138e671fb909461918fdd0c4e3e82122c5591d5108fe39188f48387070c49d41f98cb61ef20f2c5231f4e12ea0e1c7230e3a23ea02bc06500ad0466243855107822c1a007c65f0c1a097c00781190db611cc34640bd838602f208cc25f0c1a046423987ec8233197c12f80b50c1a079400786c108e6121c34e901d00a5015e29b802b1b2d003e12f860d02ea197c24385511cfe003c37b84910c5a102c0fc8623000a146c29b80570dde1bb46f4872f0cf607ac1998451038208fc34b831280af14dc29782e91611003e0ba85511cfe121c26b83c3048a097c32f801f001e015c08c4245890e154426b83c1078639fc306817500ca1bb437382e905c21cb46e68d970a6e2c22121c68d0c321a3a11dc2831fdd047e244890281c31824511400d82e205bc27f80e080170034005811e80af0d4402b41d78a16075a05fc4e3017d025629c809481f30c9c07c421d87be087211ac2d10c41082e136820a837709c40dd41398aaa04e200ac00d002905ae2a3816a846706bc4ba41db85fa076a107c31d041d07260a9877280af072402b40538aa2014a117c5430789028e19780a2845b16d43bc422b86821ffa114c2711f51055e23380d51e56055c0aa83c3010a001c1d18e08825f121c09742218aa22792106c34f0e523fea008c809002220ca105c0910f7d082617a82a084070cc415c41bf837e23d204bc5970b1606540c8821f012e2c7a0ffc1ff030a05fc42041ff9e7e21320f4c203005d075e288844109ad03f61de80fc829f06140a741b584da033a0c5c667016611c473a414f86be215c7dc8200829b153c7e3412b801200bc00ec1ff04010026017800f002e007c00e800905ce079404d860d0dbe1b540a6819703d202c408c83611ad604ac69f414d9abe050c6ad4009841a00bc0ff81d700120624464400980120794306820a8013064c0c58191059e0b840c4817f114a) (q (ReplayFast.packedGroup 6 0x1c742b1806511460e041bf87c30f42052c43e8a1f011a247c276890508da0af2039c05d09e613bc03980c3030221ea061c4ef0312095447640c18e121c2c3598645034101ce38e853f0a460e041bf807302960d1c3cf8835018101ce38e853f0a460e041bf807305d60bbc1a1833d068a1e8441186ff0d3e030c43a887310de219c3d3832b1f3e0b7c43c872f04b2065a061d01300de2342039c07302de1174243871d0a7e21ac43a8551077a062c367886f05a209dc0dc40c185061c22039c0c100de0624472406f8aaa1174243853702a201cc6cb8163096a058435582f505fa0e7c061817300de00aa039c555090e03bc07980db00e600ac00383bf0325036e2aa84870a6e05440b88d9901d600ac1828ec48183062443940658c4e096a02ec05d02ae060c03280c0817f15540228171044e03aa032c201017e0604291837b06fe1e2c06d85df00ee0234043806481b71e2c291837b06fe036c03b8039011a0196040806510f2218431381db0565036e3c5825f1b8214dc06f871d0a7e0df412a887b054e09fc14084590fae0bb44e38829077a1ae458740bf8e3a06041008705027202fc0c48873118a15541978169033223ac06d816502be140c078829081b7148c03b808d01b6225a09cc139040f062447641398a461c740c082010a7e1c140a881ff06f60e041be837f0a6e121c0c4845d10e623142aa90130592287c18f88cf1166225c1a182d104ee07bc3d18aab195e31546388c370a361ccc21f8dc70db61b943708b2f20162ee45f282730272327407981131816011404b8253040e2be2100c201030221f2100c255040109c63c58201831223ba060c18302ae01740ff80c1125504b60ff8077011a09c409640c183fe0a3c4798201114e030412a8882818307fc1bd838106fe052c2a3878b122e04ac31387a10f86108c03b8dc10bbe14dc06f80c0840307fc14788f31b1e0804441814b0a8e287c0468dc3018108060ff855500620d340518173124604346c7812b03fe0a94022871b10360802147c1ff0e3e05fc14788830aaa086c45e81e9114e0cc450f808d08c6248c0af8503017e232c076881b052301140068d9900560c0403a41e986361c7c19e81ff049e0d9c3d588251fba029c48b40c183fe0dec1c0837f124603040f4428f83fe0b4c0bf88d92026220a114c349065608a2141c6b303150a061c0837f0a4e3d2413fc37b07020a02138c627114d08fe05c8172844f020401541c9869e1cac149418380ba07240c18227051e23ba113c20d1fee23da0c1c1ff0306089c49542018402232a0c1c18304e2223c11f427190fa1d1c498423f9fee2222113cff7127107260ab81c9123a07fc49f852306f60e041bf822711fa0954446814b0a821f9427e87c90fae08fc6e085df0a6e037c2508928847f07fc49f852306f60dfc03b808d0846189c457422783fe062449f41d384da074a102cfdd049e1fe20e4c1ff127e055c3c588fd0306029c446416f8aaa028a0b4c48f021a03b477c415783fe2154099c13302ae0604421415782d2089a099c1ff03122152096c37b06fe076c569412b83fe148c09941298c4e1e843e18422818307fc06089230a4a245a006c0450019036e1bd837f0c4e108c3e4882b1fba0acc39188fc8183147c2908912817f149c100407980ce0d4c29b816f1b32042c28580970256070a033c0ad201d017606d810300ba210c082884b06a61dba02ec0bf01b601e4081810500ba062407f88730572233a02ec1030656041402e886f1f3e1cbc444405d81fe0cac082834d1dfe05cc02e84ff00ce370446a80c1156d017602e812906fa342206dc0bf025a08140ab81c9047e0d3406d871d065608a44a240db8e36036a11fc71d0521081609680bf03920624439871d111e23f2096c079017e055c0e4837d070214f426587410fea1f7441287c503120dec1bf812d10f621cc29b85230f16287c6e0887910c201dc3138422825b14f412a88ed08ba148c50f88c50ad2225c18f84571fba1c0447586230332023c09682f50f0e36620f1c55b0145077e096883282af07240ab8189109d055e421852303be21742ad837d070214f426587e30f321ca4463871510961acc0ab82ef036603e442441df86be08fc13841c98a7a052c29181de817f01e40ff8855124602fc49f888f1106052c0bf8545020623cc19581ff033209fc48b41c3804e3aba05fc5430a6e07fc05f8883029605fc08181df11e6370404781338a52245a092c54306861aec08281c305a209dc3cb40bf83fe11744658537017e0494479871f046a23641a9812301e603bc096816f1b32403c029850b025504b60568204824b0cac1a680f6817f07fc48b852903fe1174465831f0a860dec1c0837d06fe287c4538627017e23cc19e871f05aa3f744118829105620bc3ed82830f1a1f243a284cb05e2108c1b38125040e0a6205fc53706f60e041be837f1b823c041a680770102108c01387c3015a1f6c0f1816e81470cac1a680a280f307fc0968295017e2154441813303fe072448b8527053a13fc2828079119614c410086270e361c7c45382a511e501e62498f7706f60e041978afd1c820ad43e984a101be0abc0af82ff060e02044108078856b150c1c0837d0fb60a0c265812915b50a7629381ff06f60e041bf8463114e189c29888cb065e18f40b280df00ee) (ReplayFast.packedGroup 6 0x36c04041d78082064c22c8a69027602cc53581150e3a29340cf800d01b628cc0968a648327064c1de81811132270a0c9c041028a223c0c9419b8aa2066a0cfc18712ed064e539855508ae116453480b3077a081c3d9844d0bce075a0c8c55d044d05a638e8a7c82bb11b43d94157821a044c04b413b86b602cc32d847302760642020c189008104a618c819e81970c6c1024041808225340c089a1137604a40ae9007138a0d140ab80cb1385055e50f818b13321acc7a58fdc819711cc4a689bd0196055c4cc89a706620234136812b82be033c05580af00bd04a6020818102d205ba065c42502560aca020c88f2026157405982a103460bd41808335021a044c11f8129001a036c04b85231f8205940af802b0082032c2368473058e1ccc11c853f0ad21fc4418870b0c8a11546e38d371aa235ec0c98237142508e611c8a548253223c11f81a30226043415083350166061c2ae822712f2260429f8473036a25647ee8425104613cc418812912ed08fe0d18113021a02cc11f809703c211cc065423f830e157438e8226836b008c0da41698302057206dc5370aaa036c04380ea810328d40968a6c801b15540b4800d010e0204022802b02e108ee35282d104ee03a427c400d8aaa05a4078800d0056011403a423994fa04b451d42279306223c58440f1865e03c40af4225830226ea03acd99060201d4075421f8dee2402103c3bd1e560ef42a887b3043e3b6410342238302274a10fc3bd1bc5086e087823a842f06044d7420f875637f2103c61d0ccd080611285c1043d07fe28b8813000107c638e8a7483d31c7451d41e387de0f8c67b41e18e461c7454441a180920f040d040bf85ce02fa0edc48709ae018473f405795ae1b2c02b41b99eda088a0d0c40508ca112a0cec4ef13ad066e76c84e0832f18dc3178016832734d469b8d511a4a15e46c54183a00a08740f08d6c80af121c02a8057074219ba03ac50300e905ce22184e082df1c744e2416d88b237ca0b0c65d0e9d05767fb89c282af14fc25d81e5104613b44188129138d04b616882168257208c1638831025311ac060410782ea285a018c19b033a041c01840d981b23792092c6f51bd900c60188580820f00c439e40fb8a4e1a9456340f98d521ab40244039865e00e207bc82515a61bf427b820e81eb0cfc0d940f38e462a0205fc60d1bd102de38e8723150501ae1a787291fc500e62998cd702c600e41a9810700d639f2052c32b1f4502561a482dd043101ce305881e80bb0d2c3978dc4808f1cbc54a40318062061c02340578d961b0400b4047806207fc023818511e5011e0ff803104aa05e4441403183fe015c02e8047124600c407b404f8a7201ca018c05703fe013c018888302fe0494479404f80ae07fc0188883008e248c02788cb02fe23cc172837504ea24e2027c52703fe0dec1c080e90d4a12943e9804f02e501ce23b8151080a154405280950a3602ac057848f000d013e0a5838106fe07c2018c1ff00ae011c49188550062149c05b88f30636013c0b08ef502be13fc48b82f506620cbc6cc88a71196027431386a505aa1c0c4118781043622f419c824f03d207bc07d8239127e1c6c349404f83fe015c05b88f310aa00c4023892300ba037c03982f506020d6c0b2893f0a0603cc46580ed01e2013c272816d125601d4015407381be07fc02b8047124621540188527017e01cc465832f01da03c40b284ff008a366205fc1ff00ae02dc479871b0e3e24fc38b8938816f015c0ff88550062011c491834d0bbe370427f8d99104202dc38d89e2816f037c29381ff00ae215403988cb016e017a018c1ff00ae011c491805d017e03d4479803101ef13944954031869a155411f803081eb015c0ff804712460174272892b10aa149c0ab808f025a245a079c5270e3e01ca05fc1ff00ae215405f8123122d02fe02b81ff10aa01dc0238923017e023445340bf8a4e07fc1bd837f0c4e108c3e687c90efe20ac7ee84990e361a9446580f911e63fd438f88bd127e0c3449c404783fe015c42a837b06fe14dc02380bf11063c044798a1f02c2048c4538077122e04ac313812d08461c7c3e6893f0efe08547fa88bc817f011c02b81ff10aa14dc0bf8f0111e5011e0ff805710aa011c0ae80f5119603cc07781291106011407b883301b60d4c49f80bf125504a6023807703fe015c42a853706f60e041bf814b02fe23cc0c78463011e24fc45389170256151c09441258e5e24e2023c1ff00ae215429b80471b8223ca05fc12511b1011e02b81ff008e24ac05f816e82e724e47fb893e817f07fc02b885501e603bc29b80be82af07fc38d871f03ba24fa023c1ff00ae215407a88cb01e603bc29b8157008e24fa0b7c17f1105011e37981ff02fe220c1ad804682af07fc02b812502fe23645658882828b0ef444c4139890e0294202895b017213d2099c3990289015e02b813280df1204065405780ba015c037813909de13a4494820d123d04e603784ef040d01be03784f309d2060409c887d041a223209cc1e3027101be27984e90312060447288ef00de21ca09cc90f00de24d2008c35b002101ce1bd83810d4a12ec70884a480af017403980568187023413680658902034a02bc4e900ae09c448a40578e3a158c03288a30a460dec1bf80c3083a01dc02b853709de247a061c5230a7e)))) (q (q (ReplayFast.packedGroup 6 0x29d40c0806913a5018638e8047831200440238a7500821cbc0308069869a0a4a030c0110445011e0208011001e14fc023818108ba01840e789bb14da2b2c32c8a4e80c3073c53740478022003c0c0804700c201a414b8a3480d308d40348297149d01a6114803f008629b2030c00f0022060402389bb13560cac13a8235156e26ca023ca6f052e2732020c189002201040c38046808301840178011030e25e44c78041055625c411a896880c3003c00881871311011e38e898e805f028c008c0110e460044017804700d215744478192808f00bc0238061020e0d3c008871b00c70cac1b84061805e0892023c02f033a0042017c0110e3600bc0e3804680a7017c0b34047805e014c0e48011001e0184366811d008e159c27484731a8901860c089be80a700bc448894c808f041408189b0808b1b2416d8ffc805f003c01780a5008e014c23981a30542018400982ff01f2018c02c804480c711cc03182731c610116173804480c302cc23981a30d3a113c009863d00c2017a022c32f13f6005404d8097008a059427f807480cf041435d880a808f014c060802f014a0a5c008800f008e02dc0f4871d0c4e019c2988a7c80cf159c023871d14aa09dc18e82090a6e295471f8165012e01dc056806702ea2872033c6270a420cfc0f78421049a3f6a029cacb0149010e03380790152010c0e1802705ee021c04b80531f7500be008802f04aa061c11c402f805e0042061c243045a1902060c0110e36029413585650abe061c290800f047202dc198808d143e03040af816903d21214061873b0e3a29ac29880f1071a1f5c62a8d33082213f2078c6a509450306198808d04da03c40af80ed008a0322052c011024a01a61028010805f1c7406040118312004200ec331011a007200cc10501e90046017888f001e06040088019005e270c32d89bf09d21c943c2811d136204146a54019805e01ac007802f003201a40c08891133e029422b89af007e275c0eb826f1c610296274873680d322441124019830201a40e489da802300640b6802f014a206c1968181011a057c0088397138505b600c8181005e0294017800f143e223c4d389bf007e26f2052c1870e0a064200cc02f014a0064113401d9d1a20cc005801d02bd02961a782690149058e1348218805f062401740258a6e0234198826d004903fe126821081af1aec266402f805e035c544825502d9035e06b802f001e14fc07f8163035e2a041fb86bb046a041441b8a390e8211744058a7a82c703fc0178acb020f06044e140ff81ae00bc0c080ff04aa003c0d789db07ee1aec11a8105106e085c3a0845d0492275a07fc0d7012b09bc04a40d781ae00bc12a81871301035e017822480d3061c0c08950805f00bc02ec0b308e62bea017c00f0302272402e80d7202227140348263049613a429085690fe220c401781f080d309cc03440ef8cae1a32034c18109d22684077899908e60d140f88fdd08b2208c4e388310c1638c438586450546034407f89bd007e01a44d340ff8156054429b81c30086025c17e848b08861002077c4730662023450f81d302be26f405780ab007e017c4d340d7a0222a0c4df8107068a2b2c05984730542068c17a81d313de3f7441188310e16191434e844f02c6035c156405d801e272480881871306061c4be84e9129a14842398acb034625bc07f83f70d7620dc41c87410fb2133c2b483af08b21f040cf402f80ba00bc0c0892080bb098c02e40258126059c07780cd004e00947e040cd815e0332020c2750479003e0c48041001e07cc0c082c9137507ce0f9813d008107ce00780410592028a0eec71b03ba064a007c04102ea003a0aec26302b9072e3918238808f1c7439189f4801f0104007871b06b2011a0b0c0b51e05057632f829e808f003c0238125830205ba007c1890302011c4e1815d008e0604290804102c2401c092800f0ad10576023818103fe01044e182630fe620942908fdd13320cc40468dab0c461c0418f8397134d0496020845902ba26e2007c4ef001d00be131835102a20cc40f9808d1b5608040928033005e072a0b7c72302dd08e638e898283ff011c4a6400f801e26f20f8c4251331078605a8a92808f010409e804683af0cac1438e3f012d057605a865f02b9067638e816c808f011c11240c1830e06044ab40478082098405a8fda8083010410680468147061c0c0894e808f011c0518041030e06044c789d3052e2a72023c04104aa1c74051818113a2010413a80a3030e06044a7832b08e607c44e58fcf008e26ac09689b2814707840608a2d008203040f081870302258c4d285552026028c006871d1422289c0968a0a82e707fc0b940c1808209540f080c102db06044f040c18e3a0d1429f81810472078411f899f03ae208c41688310fb21c24359818b13ae06740b68425138e115c060423f83c206040208239065609a40468a1f156e275c0d7812d135e0b947d58218847301040f08226846f02740b5422784aa08960c08207830e25520b9c551077a204c3d98e470a2202745708172840b1c6c7cb41f186560a1c71f8e31012d07864e4804083af3f744cf411f8dea047a01fc4e5007d064e0f08dae80d70c9c035404183120102040c339067a2892020c081044a0204020819308b2271a040c1d7016604545398a4f027607c40c38979001a) (q (ReplayFast.packedGroup 6 0x61c001800f04aa06044e48954801f000c2ae8b09039e259c007802f006a03744be901312de04b4020897a806b2604001c057032e084c007802f020e037409180df0a72023c0a880030ac600d40c081f3137d00d6007802f014a082a001c02f0006401c083803700c204cc4e384f3001e00bc0cc83150a4615a401a87f280c306044de4037801e00bc0cc82fd0246000c803855d092607940438354806b20947da8256804f03540aa8311041202ea001c0270006063c0884003800600d40c48003031e06044d34027806a000e4478003031e2532001c189005e000c01b86c70aa6054437984870c3e135c203840903b6002401385e90e323cc201bc02f00e6000c3638553005e0a2401b8539011e054412b806120023cc472c8718806f000c01785390de604e2001c88f005e023c001855708ce00dc03981668007003c017818f0246037c0c089bf000626f2030d00101b206f202bc78b005d01563228f288083054c29a821f0232121c02b8055024d003e1028061001e1c6c2ae8193008203cc7fd82f503ba07d40cc817d02dd01860078060802302d4110400f801e00440c381ca801f004409280b7014e003a05bc041016e00467fb80410e4600440398a6e80830814090804102de15740c9817d111e07d20b7c723130104861028120825f197c0ca80b5166d04860978041039601740be816e808315741078041011e1e2c0c98217006e04820b3c1670356080210bc20f00821e2c2ae8193039e12f438d8217030207d210bce8d101e048c031c00b1ca10106020820f00c21c6c1a7806280c30044030420f825e083c3c580a70249083e097804081bb03741078213805e06040c4818704261e2c0a789a68427073c4a4420f806a037606e812f80e600ba06ec02f041e06042ae812f01ba2c2411a8275047a252a097c9c9030e062401f812f005d083e139808f08f6034a0cbc0a7005d02c612a89c6806f155c04884670a6a2b940d583b70c5e082401b8ea90cca02c40cb830914b5042e31a8ae50215082e293820a83ff119c0ff40478a86011a0f8c5271fb100962368024821711ec08541ab8a6a06aa076c0af03e1004620780108107020c0764169863e08ea090c557080a14d423381ab02d20482105c6a509763844253420988ce05a2039cff700e5081e19c833d12c9000e271800280f31a7403c41cf8512073a100c1691d5106ae0aa848b0379001e0d5800683f30f546c141cf806a060408881f9039e081a0fcc11100d61e2c0204111831206042ae8111002226ea0b4c535080a02bc055808502d2001a0dec6f30aae114a090c16708a101ce392847b080a07e432d8557024206f4057844b0d7e01cc014868683ff14e412b808f041d07d639189c283e703544de41f18aa2119c7f641658c46064209cc165085504460a78b08806b223c12a803503120104053818712cd007e322801e806b223c0c4818704aa01040a782390082053c4c08041029e044401a812f823e25ea01ac14f12fa13a44c1853f090a011c01a896e82231554020847b025e02cc0888e690cea0f0c0d180cf021a0212097c0b30ab2402432b84730eaa00a40c8411f88f6054c2ac811f0221035606a800108c204e4097411181660912085c0910c6a10cc1054035816622d432880f90ab211ec734835304fa0b6c79982d90216044430580850dda00d41cd802c823f195c202811f009200a41d088c083d30b9c139866883c71b0c14241d78e36203c0c9419f8a5a0c7403d819f1fba208c416879d0e860a320e4c277067e1cd421c41a788f6023c067415d88e605720d2c7250d921e14374864f0caa01520cfc62700f6084c7ee408184de02020cbcae5023e065a040c27301022a120b3c4050a6a37ac72c8dfc8103059c1398081014e06144c9416784e6069a052c467071637f2043c53902c90206137827314960974043827303261ccc1268265033e181c665808105aa27c45388a19150e069418e8fdd03de0d1405240818c0e064c0e489fd14e20c6c510808102ce07bc07bc0f70f5507263038193063e14a4380882f0e8a059c54241a593e2069453841af838606ba02dc05b089d021e44780870e523e5c04341c38386078c03a41c387ba0fa41f58cfa810f021c0d341b59a322ba41eb8d06835f2d1c68b41a7950a05fc4ee4087834e1a0c0cf8605010e04820d3c473033e196c3928686834b28640f78250833f09941398584833b019c3ef870c819b11cc0664051802e014434d40678a86019a0cac2630cbe091a0c8c273114103be23980ee82db109c41b8795045504261a381090d7639143864169874610c20b3c3671c1e0cf451541658aa2023c0a8840508ce013c0d340f588e60692078c023019103b60fa8fc081af27c403d897e81831cb40ca4059834602cc02c869d1ce6378a054c62701523f72032c27300c902b640a8fdc815319b441540a58516208a051c10d0369021e1bb803680f30cbc31e80ed012e059203acd771b0e0f9468c40699aaa355c20a8d2a80c31c8c539402f805e223c020402f808200440178189030226ec0e489d0808b1c940224041802201840208a9c80c314fc008800f0e3a06240c3818100c229bc4dd89791596293c1fb8235020a1aec41b8a350e8211744058a6c80c30954020801103022742023c3f7020a035a020c061008e1c6c02080110e46) (ReplayFast.packedGroup 6 0x104035800f030a041c0bf8037001a06f422e802f09ca000c0bb8057032600e2035c04100d6029a021c00302ee023450f833102be07c40174003817e0104001800f030a05fc08380372026010c0de802f03ae00fa001c0bf00060b841a48219020e05e405940bf817e003c0bf80b2817f02cc035c17900d61e2c08340b3959600da053c255006d022e11a81f4810b04440bd816303063422040c1e703da0b0c0d8403b85a60b54100402b8312076c09681f48047008c08c834501e5008e19e833901a9006e31881a10051000601d800300460004053808b08e6019a000c02304aa0004059811500760204042871b03ba1c7c0e380d903e60554015801a810b06140838205027204b408f81268047095400080b30076000c04284730116008c040c1850265008e01d800301660954000808508e6022c09d8023030a0202011c255000202cc01d8085030a0b540018473011605d40d180cf024204340898023019608aa045c0b30346055c0674085822a01040bb81dd025a061401780db020d00ee44780f1010a0954000800d0076028c3d8808a80770954000800d0076028e0c28106807711cc0598273019e09cc042825500020034059808b06ae3fe432f81f7060e0be4173803a8117061409040858166045412a8001001a068c0868113030a08140b7810705a611cc13980cf010a020406581388037047c0e740018aaa02cc007847300021c6c00d80f102e20434089808b019e0214306819105ce030a045c273001d006e00d816703f2000400780b3022a1c6c0ae811901e607d41a184730006062413b80e5064a14b40a4855502e2033c086811300ee008c0ad875b030100ae07283250a5a11cc0b28226803702cc00781f9000205140c781150e36057408c80f303ea0d0c06480a7001a036c0c081950312076c0f7852909e205a2000c0b3022a07d4000800d01b606e2000c00f04e602cc2aa800f08e600ac206844d003604540ba8119014603b40c081ef028a00040b3814903f203cc0fa834302a605c406784d509a6021428d81950a76067c05f81888057155405981750232028c007847301ae05c40da808b005503b607680d68147003c23980b30aaa028c1e181130fdd028e00780b308e61554051817081af06540b383250302035c0f78fdd0c4e20ac068877b01fd06e60dc818883f31d1c00741b9825a076a07bc33903de03dc0944141800633ac0a08d5c81e302cc13281a3021a044c07840c9811a099405980c8836b02cc3e541b38c22079a0cec5bd0dcd060e0bd83d31a3505ee088816307d20f44685416387da0fac0fc41318eee07fa088c1b515d20fbc1ec8d80820b261c0c28a6880fb1404284407580ea060c10e807c81bf35946b484151a61021e0fa80f3033a076a03ac18300ea0f841e48d0a80eb33ec1ea8d7080d705fc03a806b0262003a035c47102f201d40bf806b026226040078a810a663f5203ac06b02fe05e4033871b010e26040078a8108ba0cbc66b8a7b00ee05fc007817913023edc4f985330c4e3f7441587c901be115c23f8075083d037e735800e810f01ac0bc87310e3606f408382e5010e058c134808d1f55021e10680570a8e0d1c19382e51fce00d40338529020e052c10f817d0b0a0c8c7ee81ef0482208c41787a50eba20c438480950466040415b816b046209bc6ac406b82fe05e403381050e36021c06f810708ba00bc272806b00ae00e404a817681bf1cc4043c71b1302003c22e8533010e3edc53d80df13e6121427285251fba20a43eb84a1071a11a4534410582fe05e409889811f5a003a033c067020a0ac40884105830a2632033c1111fca29ca023c3a5037100e624280468043280c0bd899f00ce05f412a89f3004200e411c402182fa010411580210e3600fc0218a0080cf05f47d789ed140605f439889f304721c6c0be8727140e0fdc41b87410f2a1cc44f9833d0d7604140d9806700821174500417b847605bc11e817b13e508f67f2817c84770ac40be4239830a05ba115c22b02dd08b60c289f284570614115817d13920602115cfaf0e621cb44f9416f82de3ee44af41f181be07c2108c3210f1e0842114c95f0c4e2632113c2d104ee1a9456742259fba065205dc31b1db902060b3871f02a901060408041135e061412a8a38810302ec4b64041817625b40bd8a391fca0102001c0030101035e00180d68447000c16242218006261210fc0030c0d085e001883a8427000c4d1420f80062a7a104c003141d081600189728403000c51841f5800629420f9c00314c1079600189d483b7000c53c41cf80062a8a0e5c00313b1070e0018a7e837b000c55241af8006254a0d5c003139d06a600189b48333000c4d64197800627020cac00314e1063e0018a668313000c51b4187800626720c0c00313e105f60018a0482df000c4ae4167800625fa0aac003132904e6001898a8267000c4b5412780062642092c00308bd048600189608233000c50c411180062a62083c003132503ce0018a8681bb000c4ef40d980062a6a06ac003145502ee00182b1149502de31981a8814b099406940178dea1bdc00b40878a6618f203ac38d14d101ce001877c80c306bc0e1806100ea0f846bc406187da2c9a02dcdc700b6373a02bc003154d01060018a4a806f000c4ee4035800628a2017c0031541003e54280038312))) (q (ReplayFast.packedGroup 6 0x4604f815100121ccc30684730082004c008801d05ce0cbc013835d00561a2432b865101f207a40f6804d00923ddc03681fd00de1d540208223023a012c6a28d491a5202246a0402b802611cc335858d00b607aa013c473002602d432f80bd00f10076008809f00121ccc38d8041007600ac0bf818701ba06a40d580d7033202b4038812d0396056406c4011813e0024399860d08e614e40478dfd029e10fc00b801d002201d200ec43f0026006e0f38dc70071005e2398013003a06cc58c8dc701b500260098009002e02440dd810b0001005e00484670082004c001801b03ea03cc0cb8181029600040ae811903de18340c8868d01de188c3228005013e14e40478017038608bc04386d70311005e2028551002d006e000800908ce103c020801b0446047430680271a8e353409287d1100e3c6c0458cde804f0104064401b806e01040648027008205fc06c800d025a006c0cc40378082013a004c041006e0024027c17f0351002601b800900820324169804102fe035c0ae8000806f000400481810082065c0a581f50202004c239815d0c1a064408c868d0b0e01240f4803b03120724359806680130104009808300c207d40798197000211cc30681910d1a090c07786230c8a051c01d8189063e09dc0278109001a076c0e1808d019a0022015c041032e03cc0fa8189005600dc0b686b303160032030c013000218340a3817f008206a40398061033204b450f80d880d70b6c36186a90dd500f6009803c80cf1834239819d03210166033833b06720cdc02c830d1fae06a2033c2211596085a031c03b05aa2b2c0cc405f818202c40318cf4807b00f4069405984262b2c104404f8d4a03ec414878d01d20a6a023c013008e0234049806b075100a634d80288097017405f820e807f05fc1b280d9039600fc0cc40438e4a183401ac01308e606fa010c47101c9007e00980d2803300646ba8cf7016e35b200cc01f0032029c6bf401f9a0e029468b401d9412004e139801d04de004c0bf81791301004e00f8013003a255200fc185002609bc4e1401d85620352009c0d51f720354238801301aa153c31f8021030a004c00f806700f614ac0ba826f049a286c53d801d03de033a010c01304de0994116401f88f20352009c0d504ca007c0b7801304ca007c0b780c501aa14cc7358020803f035423c817504e6223c0218963132e09bc4c08067003e404c119871f05a6032a00fc03501aa153c00f80590ad9010e06a80c51db500d606a847d01aa11fc447854f02ea09bc132824d0ae6053476d871b0b0a08a44c08207017500be06f80430069007e23880d4803b09bc13289f30c4e019a00acf7d01a5003e0ed801f0329001e06a832f04fa0b6c3aa801d0002001c15489fb002a003c1e1802f0135001e00084730eaa1ab407c8e07009602ac003805f0435001e3aa800108e61ab407c804b01560b6c13e804f0786001a027c6cf009e045c057819a809f0b6c13e8006803b1b3c2a8846d077a137408b810f01fa135c04b80ab0a020072017c097035a01440fd8fc0801f0cbc071827d001e11cc306802e8037095c042801b0dea013a04fc0d5013e2c22006c041001a2c2204fc0f5000100c6050809f046200c4128403b807607d4168818880db164c036873881cb11cc00040c782fe06aa062c0d50a66153c06380c501d502ee2b6851d017604fc0a18d1c81b7076401c40d983ca3ee44eb40d78356061c065821280ab20d43ee870b00aa132a06ac2730001033e0738210819305fc039401987ca0062061c3e1003103061f58018817f13ac00c40b787b20062059c3d5003102c61e88018814f0f3c00c40a587960062051c3c90031022e1f680188037154400d408987be3c9a023cf7d008d02160e6813080ff0224052407588e604ba038c47302c101ae13380b680630634018406387ba0062005c11b001501860c281ae80bb13c400c40578d120002029c06108060062021c4170f25010602e8000802f18c40148017091900e62008085003100de0c481c3011603ca01ac0df1a5a104c697402f87fa01d400c401f871a006200ec32f00a5006600c80b11f8a063a00cc01d06be271c00c81050a6638ec238801d8002006602e89c68027120c060400f9eda2d0a006c9c90001002e7fb800080070c6c1918180800300047cb800b001e05f418e800302ee003401b83410296000413b871b02f2041c3c580671fba208c3ce81ef027a00d2007c00d006e003c0bc8106801f003c38d800302ee002c1688042801f3e5c000400d84aa0006005800302ee000401a800d001e015c0c98235059206f2007c001006a0854006c03702fe003a000c00b001e000c0bb817f006e004c007800d0002000c00e80a2801b000c007800b051205fc01b800d005e00640ee8185020e3a3409181df00c50066007800302ee002c0be824f02fe00dc017835b0ab60cdc16881290f521e043c8801f037a0064359870f0c8a00e200fc7a90f02003c001817702fa093c0bf8037005e0d6c2ad8337003e00e63628e60805f003c0018177001605fc01b801380ae064c11a800103790036007817d049e002c144821f0b0a0502005c00302ee0104035800f05a606140bf8107006e0544197814f001a019c01786f3042a156c746883306b6007401a88210016004c0be807f019601c438d8df4805f) (q (ReplayFast.packedGroup 5 0x75400d4001800e000401080130016003400a40018042004c00b80050002003c068801f0022002436c86e509b602e409a40178042014a007c01900be00640078cf901463422008c013026e0342007c0190166030c6b7400180fa0002006cfc70001002e31f80008013152400040078a960002002c5730001000e23c8001800200140f0800505c2000c0e28013157d000e0068007006600140f1800d0c5a18cc016863500060d7c17084730082004c584817f003a01fc1cb808d08c60cc41d6806302be140427f80691ca2136c01f40078006010c239800706be005c38f804100262c240bf81870426018c197814f003a02a403b812a800f000c1af8043002e1c7c006862300822c240bf81870426035c127814f01ee0662002c00306be0012001c9c90006001630680090e4a00d2001c041000627245844003812a001413e82e109f6076c293839700060114079832f0082065c00686230c1a11cc009800704821c6c346806b009203e40db4007812a001413e82e109f6076c2938041032e01140798547068e0e5c001800d0c46183423980130c8a1a34003871b03860d543808103090a208c41280550eba08da002c0950082065c170800d0c4618340098189000a070c081853103b6078c0d280f300161c6c008800f0232008c319862d00a1008e32386490082065c1a38189063e052c170800d0c1a004c0c0802903de06547ee88230eba1e740b5827b04f200c2007c013038207aa005c095001a188c0c48005038614c40ed84730c1a004c34682e103c603840244005812a0624170800d0c46183436781e1000a1c6c37740058082065c00580f30a8e008c367831f00260014239820303b6149c07484bb0482208c322875d02e60174105838b001e10140e8400d8c1a11cc02080130322015c38d872f0e4a1914004800d004a065c0798fe9106a209404f8027031212ec10181da804f11cc0c8872f0e4a00240068007013d0096020817f001a11cc0c8872f0e4a0024170871b0c1a004c02b865f004a080c003825700c606ac06b808d00fe01941d3802e804b1cbc04f400d88e6064439787250c1a004c02b86450e36004402c8017004a05fc32280410396150c3858835104a2b4c294800d04ae06aa012c47303221c94397871b0c1a004c02b86450022005c02c804102fe072c2a1870b106a20945848257003a14a431387eb030e0e5c50f81990d4a0362008c041032e03cc0e18fe902060044584401d8082031a00bc04102fe0372008c4730082065c0098835107220943af816b013a074c0d38225030100260048733013e004400b860d08e6014a00bc08d0132011c0128f77002d) (ReplayFast.packedGroup 1 0x200846de8021007a000c000800700160eb42dc8b3b1eee004c06880b50102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23229 : (runProg 6 (evenMask 217) (s23229,get4 s23229 0) p23229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h56 h62 h68 h72 h80 h84 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s23229 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1096,(R Z5490 u56 56),Z1096,Z1096⟩,⟨(R (R Z1869 u68 68) u108 108),Z6456,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R u84 Z2661 84)⟩,⟨⟨(R u72 Z275 72),Z4234,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1287 93),(R Z5739 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2075 72),Z6588,(R u72 Z2075 72),(R u72 Z2075 72)⟩,Z2883⟩,⟨⟨(R u12 Z518 12),Z4556,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1490 93),Z6046,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),(R Z6845 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R Z5144 u56 56),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6246,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z7770,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1143,Z5554,Z1143,Z1143⟩,⟨Z1948,Z6484,Z1948,Z1948⟩,Z2731⟩,⟨⟨Z317,Z4336,Z317,Z317⟩,⟨Z1349,(R Z5843 u56 56),Z1349,Z1349⟩,⟨Z2158,(R Z6632 u108 108),Z2158,Z2158⟩,(R u62 Z2953 62)⟩,⟨⟨(R Z563 u76 76),Z4652,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1508 29),Z6084,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2331 45),(R (R Z6866 u68 68) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3274⟩,⟨⟨(R Z906 u20 20),Z5224,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1755,Z6284,Z1755,Z1755⟩,(R u49 Z2523 49),Z3594⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4122,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z5611,Z1193,Z1193⟩,⟨(R u103 Z2015 103),Z6514,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z2785 u126 126)⟩,⟨⟨(R u72 Z382 72),(R Z4408 u56 56),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1394,(R Z5976 u68 68),Z1394,Z1394⟩,⟨Z2198,Z6674,Z2198,Z2198⟩,(R u124 Z3028 124)⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4708,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u29 Z1565 29),(R Z6144 u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),(R Z7355 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3333⟩,⟨⟨(R u84 Z967 84),Z5263,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1808 103),Z6380,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2555 113),Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4195,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u72 Z1235 72),Z5701,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u103 Z2057 103),Z6552,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u103 Z2827 103)⟩,⟨⟨(R u12 Z460 12),(R Z4500 u56 56),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z6006 u68 68),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2241,(R Z6798 u68 68),Z2241,Z2241⟩,(R u124 Z3091 124)⟩,⟨⟨(R Z719 u80 80),Z5110,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u16 Z1623 16),Z6200,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2452,Z7689,Z2452,Z2452⟩,Z3488⟩,⟨⟨(R u84 Z1033 84),(R Z5309 u56 56),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1831,Z6418,Z1831,Z1831⟩,(R u113 Z2603 113),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z5514,Z1108,Z1108⟩,⟨(R u109 Z1906 109),Z6464,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨(R u72 Z285 72),(R Z4239 u56 56),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1307,(R Z5749 u56 56),Z1307,Z1307⟩,⟨(R u109 Z2115 109),(R Z6602 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2889⟩,⟨⟨Z531,(R Z4573 u56 56),Z531,Z531⟩,⟨(R u93 Z1494 93),Z6058,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),(R (R Z6849 u68 68) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3234 u61 61)⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z5159,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6256,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7825 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1147,(R Z5577 u56 56),Z1147,Z1147⟩,⟨Z1963,Z6490,Z1963,Z1963⟩,(R Z2757 u56 56)⟩,⟨⟨(R u72 Z328 72),(R Z4354 u56 56),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1355,Z5906,Z1355,Z1355⟩,⟨Z2170,(R Z6640 u108 108),Z2170,Z2170⟩,(R u124 Z2976 124)⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4671,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1528 93),Z6092,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6925 u108 108),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u84 Z922 84),Z5237,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1761,Z6354,Z1761,Z1761⟩,(R u49 Z2527 49),Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4139,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1198,(R Z5621 u56 56),Z1198,Z1198⟩,⟨(R u103 Z2023 103),Z6524,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2805⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z4450,(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1406,(R Z5984 u68 68),Z1406,Z1406⟩,⟨Z2210,Z6682,Z2210,Z2210⟩,(R u124 Z3032 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5060,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1580 93),Z6154,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),(R Z7377 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3352⟩,⟨⟨Z979,(R Z5273 u56 56),Z979,Z979⟩,⟨Z1819,Z6388,Z1819,Z1819⟩,Z2574,Z3675⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4202,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u72 Z1241 72),(R Z5713 u56 56),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u103 Z2061 103),Z6564,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2867⟩,⟨⟨(R u12 Z475 12),Z4518,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z6014 u68 68),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u12 Z2249 12),(R (R Z6822 u68 68) u108 108),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u124 Z3100 124)⟩,⟨⟨Z724,Z5118,Z724,Z724⟩,⟨Z1645,Z6210,Z1645,Z1645⟩,⟨Z2456,Z7707,Z2456,Z2456⟩,Z3496⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z5434,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1835,(R Z6424 u108 108),Z1835,Z1835⟩,(R u113 Z2613 113),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,(R Z5528 u56 56),Z1119,Z1119⟩,⟨Z1934,Z6470,Z1934,Z1934⟩,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨(R u72 Z289 72),Z4316,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1321,Z5773,Z1321,Z1321⟩,⟨(R u109 Z2128 109),Z6610,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z555,Z4588,Z555,Z555⟩,⟨(R u93 Z1498 93),Z6066,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),(R Z6853 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3258⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5173,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,Z6264,Z1733,Z1733⟩,(R u113 Z2514 113),Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1158,Z5593,Z1158,Z1158⟩,⟨Z1972,Z6500,Z1972,Z1972⟩,Z2772⟩,⟨⟨(R u72 Z334 72),Z4378,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1359,(R Z5956 u68 68),Z1359,Z1359⟩,⟨Z2182,(R Z6652 u108 108),Z2182,Z2182⟩,(R Z2997 u126 126)⟩,⟨⟨(R u12 Z575 12),(R Z4679 u56 56),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1534 93),Z6122,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2357 109),Z6987,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z934,Z5247,Z934,Z934⟩,⟨Z1773,Z6362,Z1773,Z1773⟩,(R u49 Z2531 49),Z3632⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4152,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5658,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u103 Z2027 103),Z6538,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u103 Z2816 103)⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z4475,(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨(R u12 Z1416 12),(R Z5992 u68 68),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2215,Z6696,Z2215,Z2215⟩,Z3051⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5067,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),Z6180,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7617 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3373⟩,⟨⟨(R u84 Z1017 84),(R Z5281 u56 56),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1823,Z6397,Z1823,Z1823⟩,(R u49 Z2578 49),Z3694⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4210,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1245 84),Z5720,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 (R u72 Z2065 72) 103),(R Z6573 u108 108),(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,Z2872⟩,⟨⟨Z502,Z4534,Z502,Z502⟩,⟨(R u29 Z1478 29),(R Z6022 u68 68),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u12 Z2257 12),(R (R Z6832 u68 68) u108 108),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R Z772 u80 80),Z5129,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1655 u80 80),Z6220,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2485 u80 80),Z7735,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3503⟩,⟨⟨(R u29 Z1051 29),Z5459,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1845,Z6432,Z1845,Z1845⟩,(R u113 Z2617 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1134,Z5537,Z1134,Z1134⟩,⟨Z1943,Z6478,Z1943,Z1943⟩,(R u113 Z2708 113)⟩,⟨⟨Z293,Z4328,Z293,Z293⟩,⟨Z1328,(R Z5807 u56 56),Z1328,Z1328⟩,⟨Z2151,Z6620,Z2151,Z2151⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z559 u76 76),(R Z4606 u56 56),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1502 29),(R Z6074 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),(R Z6857 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3263⟩,⟨⟨Z883,Z5211,Z883,Z883⟩,⟨Z1749,Z6272,Z1749,Z1749⟩,(R u113 Z2518 113),Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1172,(R Z5604 u56 56),Z1172,Z1172⟩,⟨Z1976,(R Z6506 u108 108),Z1976,Z1976⟩,(R Z2781 u126 126)⟩,⟨⟨(R u103 Z342 103),Z4388,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1368,(R Z5964 u68 68),Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z6660,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3017⟩,⟨⟨(R u12 Z579 12),(R Z4695 u56 56),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1555 29),Z6136,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),Z7166,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3319⟩,⟨⟨(R Z957 u20 20),Z5258,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1788 u39 39),(R Z6373 u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2551 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4175 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1229,(R Z5668 u56 56),Z1229,Z1229⟩,⟨Z2041,(R Z6544 u108 108),Z2041,Z2041⟩,Z2820⟩,⟨⟨(R u65 Z441 65),Z4495,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,(R Z6000 u68 68),Z1440,Z1440⟩,⟨(R Z2237 u108 108),(R Z6769 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u16 Z682 16),Z5091,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1594 93),Z6190,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7638,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3452⟩,⟨⟨(R u84 Z1024 84),Z5298,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1827,Z6410,Z1827,Z1827⟩,(R u49 Z2589 49),Z3713⟩⟩,⟨⟨⟨Z256,Z4219,Z256,Z256⟩,⟨(R u29 Z1260 29),Z5733,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u72 Z2071 72),Z6580,(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z2878⟩,⟨⟨(R Z507 u76 76),(R Z4540 u56 56),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1486 93),Z6029,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2308 45),(R (R Z6841 u68 68) u108 108),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u62 Z3169 62)⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z5139,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1659,Z6238,Z1659,Z1659⟩,⟨(R u49 Z2491 49),(R Z7748 u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3528⟩,⟨⟨(R u93 Z1083 93),(R Z5469 u56 56),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u108 108),Z6444,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R Z2651 u20 20) u56 56),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3794,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1102,(R Z5495 u56 56),Z1102,Z1102⟩,⟨(R (R Z1870 u68 68) u108 108),Z6458,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨(R u72 Z276 72),Z4235,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1292 93),Z5742,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u72 Z2076 72),Z6592,(R u72 Z2076 72),(R u72 Z2076 72)⟩,Z2884⟩,⟨⟨(R u12 Z519 12),Z4564,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1491 93),Z6048,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),(R Z6846 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u16 Z787 16),Z5147,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6248,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R Z7776 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1144,(R Z5555 u56 56),Z1144,Z1144⟩,⟨Z1949,Z6486,Z1949,Z1949⟩,Z2734⟩,⟨⟨(R Z321 u8 8),Z4347,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1350,Z5846,Z1350,Z1350⟩,⟨Z2159,(R Z6634 u108 108),Z2159,Z2159⟩,(R u62 Z2964 62)⟩,⟨⟨Z564,Z4655,Z564,Z564⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6086,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6867 u68 68) u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R u62 Z3280 62)⟩,⟨⟨(R Z907 u20 20),Z5230,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1756,Z6288,Z1756,Z1756⟩,(R u49 Z2524 49),Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4123,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,Z5612,Z1195,Z1195⟩,⟨(R u103 Z2016 103),Z6516,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2786 u126 126)⟩,⟨⟨(R u72 Z383 72),Z4422,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1395,(R Z5978 u68 68),Z1395,Z1395⟩,⟨Z2199,Z6676,Z2199,Z2199⟩,(R u124 Z3029 124)⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R Z4718 u56 56),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u29 Z1566 29),Z6146,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),(R Z7363 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3337⟩,⟨⟨(R u84 Z968 84),(R Z5264 u56 56),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1809 103),Z6382,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2556 113),Z3671⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4196,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z1237 72),(R Z5704 u56 56),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u103 Z2058 103),Z6554,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u103 Z2829 103)⟩,⟨⟨Z466,Z4514,Z466,Z466⟩,⟨(R u84 Z1450 84),(R Z6008 u68 68),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2243,(R (R Z6799 u68 68) u108 108),Z2243,Z2243⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z720 u80 80),(R Z5111 u56 56),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1624,Z6202,Z1624,Z1624⟩,⟨(R u16 Z2453 16),(R Z7690 u108 108),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3489⟩,⟨⟨(R u84 (R Z1036 u68 68) 84),Z5422,(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1832,Z6420,Z1832,Z1832⟩,(R u113 Z2604 113),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,(R Z5517 u56 56),Z1111,Z1111⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6465 u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u124 Z2671 124)⟩,⟨⟨(R u72 Z286 72),Z4250,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1309,Z5754,Z1309,Z1309⟩,⟨(R u109 Z2116 109),(R Z6604 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2890⟩,⟨⟨Z550,(R Z4575 u56 56),Z550,Z550⟩,⟨(R u93 Z1495 93),Z6060,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),(R Z6850 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3235 u61 61)⟩,⟨⟨Z830,Z5160,Z830,Z830⟩,⟨Z1712,Z6258,Z1712,Z1712⟩,⟨(R u113 Z2510 113),(R Z7829 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,Z5580,Z1148,Z1148⟩,⟨Z1966,Z6494,Z1966,Z1966⟩,Z2763⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z4355 u56 56),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1356,(R Z5926 u108 108),Z1356,Z1356⟩,⟨Z2171,(R Z6644 u108 108),Z2171,Z2171⟩,(R u124 Z2986 124)⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4675,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u93 Z1529 93),Z6094,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),Z6971,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3299⟩,⟨⟨(R u84 Z923 84),Z5238,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1762,Z6356,Z1762,Z1762⟩,(R u49 Z2528 49),Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4143,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1199,(R Z5643 u56 56),Z1199,Z1199⟩,⟨(R u103 Z2024 103),Z6528,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R Z2809 u56 56)⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z4451,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1407,(R Z5986 u68 68),Z1407,Z1407⟩,⟨Z2211,Z6685,Z2211,Z2211⟩,(R u124 Z3033 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5061,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1581 93),Z6156,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7382 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3353⟩,⟨⟨Z980,Z5278,Z980,Z980⟩,⟨Z1820,Z6390,Z1820,Z1820⟩,Z2575,Z3677⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4203,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1242,Z5716,Z1242,Z1242⟩,⟨(R u103 Z2062 103),Z6568,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2868⟩,⟨⟨Z478,Z4519,Z478,Z478⟩,⟨(R u29 Z1468 29),(R Z6016 u68 68),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2251 12),(R Z6824 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z750,Z5122,Z750,Z750⟩,⟨Z1650,Z6214,Z1650,Z1650⟩,⟨(R Z2482 u108 108),(R Z7717 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3498⟩,⟨⟨(R u84 (R Z1040 u68 68) 84),(R Z5439 u56 56),(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1836,Z6426,Z1836,Z1836⟩,(R u113 Z2614 113),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1120,Z5533,Z1120,Z1120⟩,⟨Z1936,Z6472,Z1936,Z1936⟩,(R u49 Z2682 49)⟩,⟨⟨Z290,Z4318,Z290,Z290⟩,⟨Z1322,Z5774,Z1322,Z1322⟩,⟨Z2136,Z6612,Z2136,Z2136⟩,(R u113 Z2921 113)⟩,⟨⟨Z556,Z4595,Z556,Z556⟩,⟨(R u93 Z1499 93),Z6068,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),(R Z6854 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3259⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5183 u56 56),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,(R Z6266 u108 108),Z1735,Z1735⟩,(R u113 Z2515 113),Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1160,Z5598,Z1160,Z1160⟩,⟨Z1973,Z6502,Z1973,Z1973⟩,Z2773⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4379,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1360,(R Z5958 u68 68),Z1360,Z1360⟩,⟨(R Z2183 u108 108),Z6654,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2999⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z4680 u56 56),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R Z1552 u126 126),Z6130,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2359 109),(R Z6994 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3314 u126 126)⟩,⟨⟨Z936,Z5249,Z936,Z936⟩,⟨Z1774,Z6364,Z1774,Z1774⟩,(R u49 Z2532 49),Z3633⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4170,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5659 u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u103 Z2028 103),Z6540,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2817⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z4476,(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨(R u12 Z1419 12),(R Z5994 u68 68),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2230,(R Z6753 u68 68),Z2230,Z2230⟩,(R u124 Z3079 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5068,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1591 93),Z6182,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),Z7626,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3375⟩,⟨⟨(R u84 Z1019 84),Z5284,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1824,Z6401,Z1824,Z1824⟩,(R u49 Z2579 49),Z3707⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4211,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 (R u72 Z1246 72) 84),(R Z5721 u56 56),(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨(R u103 (R u72 Z2066 72) 103),(R Z6574 u108 108),(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,Z2874⟩,⟨⟨Z503,Z4535,Z503,Z503⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6024 u68 68),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u12 Z2260 12),(R Z6838 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z773 u80 80),Z5133,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1656 u80 80),Z6222,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7740,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3505⟩,⟨⟨(R u93 Z1070 93),(R Z5460 u56 56),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z6434,Z1847,Z1847⟩,Z2626,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3855,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1135,(R Z5538 u56 56),Z1135,Z1135⟩,⟨Z1945,Z6480,Z1945,Z1945⟩,(R u113 Z2714 113)⟩,⟨⟨Z298,Z4330,Z298,Z298⟩,⟨Z1330,Z5810,Z1330,Z1330⟩,⟨Z2153,Z6624,Z2153,Z2153⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z560 u76 76),(R Z4608 u56 56),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6078,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2328 109),(R (R Z6863 u68 68) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3264⟩,⟨⟨Z900,Z5213,Z900,Z900⟩,⟨Z1750,Z6274,Z1750,Z1750⟩,(R u113 Z2519 113),Z3585⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1181,Z5607,Z1181,Z1181⟩,⟨(R u103 Z2009 103),(R Z6508 u108 108),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z2782 u126 126)⟩,⟨⟨(R u103 Z344 103),Z4402,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1369,(R Z5966 u68 68),Z1369,Z1369⟩,⟨(R Z2188 u108 108),Z6662,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3018⟩,⟨⟨(R u12 Z580 12),(R Z4696 u56 56),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1556 29),Z6138,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2381 u126 126),(R Z7241 u108 108),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3320⟩,⟨⟨(R Z958 u20 20),Z5259,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1789,(R Z6374 u108 108),Z1789,Z1789⟩,(R u113 Z2552 113),Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4176 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1232 84),Z5693,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6546,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u103 Z2821 103)⟩,⟨⟨(R u65 Z446 65),Z4496,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1443 124),(R (R Z6001 u68 68) u108 108),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2238 u108 108),(R Z6770 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z3085 124)⟩,⟨⟨Z696,Z5093,Z696,Z696⟩,⟨(R u93 Z1595 93),Z6192,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),Z7642,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3456⟩,⟨⟨(R u84 Z1026 84),(R Z5299 u56 56),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1828,Z6412,Z1828,Z1828⟩,(R u49 Z2590 49),Z3716⟩⟩,⟨⟨⟨Z267,Z4227,Z267,Z267⟩,⟨(R u29 Z1261 29),(R Z5734 u56 56),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u72 Z2072 72),Z6582,(R u72 Z2072 72),(R u72 Z2072 72)⟩,Z2880⟩,⟨⟨(R Z509 u76 76),Z4550,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1487 93),Z6030,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2310 45),(R Z6842 u68 68),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u62 Z3176 62)⟩,⟨⟨(R u16 Z780 16),Z5141,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6240,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),(R Z7753 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3531⟩,⟨⟨(R u93 Z1088 93),Z5474,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1866 u68 68) u108 108),Z6445,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R (R Z2652 u20 20) u60 60),Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3795,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1106,(R Z5499 u56 56),Z1106,Z1106⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6460,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u124 Z2665 124)⟩,⟨⟨(R u72 Z277 72),Z4236,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1293 93),(R Z5743 u56 56),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6596,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2886⟩,⟨⟨(R u12 Z522 12),Z4567,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1492 93),Z6050,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),(R Z6847 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3211⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z5148,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6252,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R Z7781 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3545⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z1145,Z5558,Z1145,Z1145⟩,⟨Z1950,Z6488,Z1950,Z1950⟩,(R u62 Z2743 62)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4350,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1353,(R Z5853 u56 56),Z1353,Z1353⟩,⟨Z2161,(R Z6636 u108 108),Z2161,Z2161⟩,(R u62 Z2965 62)⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z4658 u56 56),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6088,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2334 45),(R (R Z6868 u68 68) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u84 Z920 84),(R Z5231 u56 56),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1759,Z6350,Z1759,Z1759⟩,(R u49 Z2525 49),Z3596⟩⟩,⟨⟨⟨Z88,Z4132,Z88,Z88⟩,⟨Z1196,(R Z5613 u56 56),Z1196,Z1196⟩,⟨(R u103 Z2021 103),Z6518,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2787⟩,⟨⟨(R u72 Z389 72),Z4427,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1396,(R Z5980 u68 68),Z1396,Z1396⟩,⟨Z2206,Z6678,Z2206,Z2206⟩,(R u124 Z3030 124)⟩,⟨⟨(R u12 Z585 12),(R Z4719 u56 56),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1568 29),Z6148,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),(R Z7370 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3339⟩,⟨⟨(R u84 Z971 84),Z5267,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1815,Z6384,Z1815,Z1815⟩,(R u113 Z2557 113),Z3672⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4198,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u84 (R u72 Z1239 72) 84),Z5710,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u103 Z2059 103),Z6556,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u103 Z2830 103)⟩,⟨⟨(R u12 Z471 12),Z4515,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u124 Z1452 124),(R Z6010 u68 68),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u12 Z2246 12),(R Z6809 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z721 u80 80),Z5114,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u16 Z1626 16),(R Z6206 u108 108),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u16 Z2454 16),Z7692,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3491⟩,⟨⟨(R u84 Z1037 84),(R Z5427 u56 56),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1833,(R Z6421 u108 108),Z1833,Z1833⟩,(R u113 Z2605 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,Z5522,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6466 u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u124 (R u84 Z2672 84) 124)⟩,⟨⟨(R u72 Z287 72),Z4251,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1315,(R Z5757 u56 56),Z1315,Z1315⟩,⟨(R u109 Z2121 109),Z6606,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2891⟩,⟨⟨Z551,(R Z4576 u56 56),Z551,Z551⟩,⟨(R u93 Z1496 93),Z6062,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),(R Z6851 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5161 u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z6260,Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z7845,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1154,(R Z5583 u56 56),Z1154,Z1154⟩,⟨Z1969,Z6496,Z1969,Z1969⟩,Z2764⟩,⟨⟨(R u72 Z331 72),(R Z4356 u56 56),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1357,Z5930,Z1357,Z1357⟩,⟨Z2179,(R Z6648 u108 108),Z2179,Z2179⟩,(R u124 Z2987 124)⟩,⟨⟨(R u12 Z573 12),Z4676,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1531 93),Z6114,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6982,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u84 Z924 84),Z5242,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1763,Z6358,Z1763,Z1763⟩,(R u49 Z2529 49),Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4146,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1201,Z5653,Z1201,Z1201⟩,⟨(R u103 Z2025 103),Z6534,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨(R u72 (R Z402 u68 68) 72),(R Z4454 u56 56),(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1408,(R Z5988 u68 68),Z1408,Z1408⟩,⟨Z2212,Z6692,Z2212,Z2212⟩,(R u124 Z3034 124)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5062,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1582 93),Z6170,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2411 109),Z7387,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3357⟩,⟨⟨Z988,Z5279,Z988,Z988⟩,⟨Z1821,Z6392,Z1821,Z1821⟩,(R u49 Z2576 49),Z3679⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4206,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u72 Z1243 72),Z5718,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u103 (R u72 Z2063 72) 103),Z6570,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,Z2869⟩,⟨⟨Z491,Z4527,Z491,Z491⟩,⟨(R u29 Z1471 29),(R Z6018 u68 68),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2253,(R Z6829 u68 68),Z2253,Z2253⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z767,(R Z5123 u56 56),Z767,Z767⟩,⟨(R Z1653 u80 80),Z6216,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7733,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3500⟩,⟨⟨(R u84 (R Z1041 u68 68) 84),(R Z5450 u56 56),(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨Z1837,Z6428,Z1837,Z1837⟩,(R u113 Z2615 113),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1124,Z5535,Z1124,Z1124⟩,⟨Z1937,Z6474,Z1937,Z1937⟩,(R u49 Z2687 49)⟩,⟨⟨Z291,Z4326,Z291,Z291⟩,⟨Z1323,(R Z5779 u56 56),Z1323,Z1323⟩,⟨Z2144,Z6614,Z2144,Z2144⟩,(R u113 Z2927 113)⟩,⟨⟨Z557,Z4599,Z557,Z557⟩,⟨Z1500,Z6070,Z1500,Z1500⟩,⟨(R u109 Z2324 109),(R Z6855 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3260⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5186,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R Z6268 u108 108),Z1736,Z1736⟩,(R u113 Z2516 113),Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1165,Z5599,Z1165,Z1165⟩,⟨Z1974,Z6504,Z1974,Z1974⟩,Z2776⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4382,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1363,(R Z5960 u68 68),Z1363,Z1363⟩,⟨(R Z2184 u108 108),Z6656,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3011⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4691,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1553,Z6132,Z1553,Z1553⟩,⟨(R u109 Z2360 109),(R Z7021 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3317⟩,⟨⟨Z953,Z5253,Z953,Z953⟩,⟨(R Z1786 u39 39),Z6366,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u113 Z2549 113),Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4171,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5662,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u103 Z2029 103),(R Z6541 u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2818⟩,⟨⟨(R u1 Z408 1),Z4487,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1425 12),(R Z5996 u68 68),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2235,(R (R Z6757 u68 68) u108 108),Z2235,Z2235⟩,(R u124 Z3080 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5069 u56 56),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1592 93),Z6186,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),Z7633,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3382⟩,⟨⟨(R u84 Z1020 84),Z5293,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1825,Z6402,Z1825,Z1825⟩,(R u49 Z2587 49),Z3708⟩⟩,⟨⟨⟨Z244,Z4215,Z244,Z244⟩,⟨(R u72 Z1247 72),Z5724,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2068,(R Z6576 u108 108),Z2068,Z2068⟩,Z2875⟩,⟨⟨Z504,(R Z4538 u56 56),Z504,Z504⟩,⟨(R u93 Z1484 93),(R Z6026 u68 68),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),(R Z6839 u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z774 u80 80),(R Z5134 u56 56),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1657 u80 80),Z6224,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7741 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3506⟩,⟨⟨(R u93 Z1076 93),Z5463,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z6438,Z1850,Z1850⟩,Z2628,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,Z5541,Z1140,Z1140⟩,⟨Z1946,Z6481,Z1946,Z1946⟩,(R u113 Z2719 113)⟩,⟨⟨Z300,Z4332,Z300,Z300⟩,⟨Z1347,(R Z5813 u56 56),Z1347,Z1347⟩,⟨Z2156,(R Z6629 u108 108),Z2156,Z2156⟩,Z2942⟩,⟨⟨(R Z561 u76 76),Z4619,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1505 29),Z6080,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,(R (R Z6864 u68 68) u108 108),Z2329,Z2329⟩,(R u62 Z3267 62)⟩,⟨⟨Z901,Z5217,Z901,Z901⟩,⟨Z1751,Z6276,Z1751,Z1751⟩,(R u113 Z2521 113),Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3922,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1190,Z5608,Z1190,Z1190⟩,⟨(R u103 Z2010 103),Z6510,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2783⟩,⟨⟨(R u103 Z345 103),Z4403,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1380,(R Z5968 u68 68),Z1380,Z1380⟩,⟨Z2189,Z6664,Z2189,Z2189⟩,(R Z3023 u60 60)⟩,⟨⟨(R u12 Z581 12),Z4706,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1557 29),Z6140,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2383 45),Z7323,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3325⟩,⟨⟨(R Z959 u20 20),Z5261,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1796 103),(R Z6376 u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2553 113),Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4187,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 (R u72 Z1233 72) 84),(R Z5694 u56 56),(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6548,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,Z2822⟩,⟨⟨Z455,(R Z4498 u56 56),Z455,Z455⟩,⟨(R u84 Z1444 84),(R (R Z6002 u68 68) u108 108),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2239 u108 108),(R (R Z6772 u68 68) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 Z3087 124)⟩,⟨⟨Z714,Z5097,Z714,Z714⟩,⟨Z1604,Z6194,Z1604,Z1604⟩,⟨Z2435,(R Z7668 u108 108),Z2435,Z2435⟩,Z3460⟩,⟨⟨(R u84 Z1028 84),(R Z5303 u56 56),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1829,Z6414,Z1829,Z1829⟩,(R u49 Z2591 49),Z3718⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4231,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1281 93),Z5737,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2073,Z6584,Z2073,Z2073⟩,Z2881⟩,⟨⟨Z510,Z4551,Z510,Z510⟩,⟨(R u93 Z1488 93),Z6034,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6843 u68 68),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨(R u16 Z781 16),Z5142,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6242,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2495 49),Z7760,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3533⟩,⟨⟨Z1091,Z5476,Z1091,Z1091⟩,⟨(R Z1867 u68 68),Z6450,(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1107,(R Z5505 u56 56),Z1107,Z1107⟩,⟨(R u109 Z1905 109),Z6462,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u84 Z2667 84)⟩,⟨⟨(R u72 Z284 72),(R Z4238 u56 56),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1304,Z5746,Z1304,Z1304⟩,⟨(R u109 Z2110 109),Z6600,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2887⟩,⟨⟨Z524,Z4568,Z524,Z524⟩,⟨(R u93 Z1493 93),Z6054,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),(R Z6848 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3216⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R Z5153 u56 56),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6254,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7797 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1146,(R Z5568 u56 56),Z1146,Z1146⟩,⟨Z1962,Z6489,Z1962,Z1962⟩,(R u62 Z2754 62)⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4351,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1354,(R Z5865 u56 56),Z1354,Z1354⟩,⟨Z2162,(R Z6638 u108 108),Z2162,Z2162⟩,(R u124 Z2975 124)⟩,⟨⟨(R u12 Z567 12),(R Z4660 u56 56),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1527 93),Z6090,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6876 u68 68),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u84 Z921 84),Z5236,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1760,Z6353,Z1760,Z1760⟩,(R u49 Z2526 49),Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4136,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1197,Z5616,Z1197,Z1197⟩,⟨(R u103 Z2022 103),Z6520,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2802⟩,⟨⟨(R u72 Z395 72),Z4432,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1403,(R Z5982 u68 68),Z1403,Z1403⟩,⟨Z2209,Z6680,Z2209,Z2209⟩,(R u124 Z3031 124)⟩,⟨⟨Z618,(R Z4720 u56 56),Z618,Z618⟩,⟨(R u29 Z1569 29),Z6150,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),Z7376,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3351⟩,⟨⟨(R u84 Z972 84),Z5272,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1818,Z6386,Z1818,Z1818⟩,(R u113 Z2558 113),Z3674⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4199,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1240 84),Z5712,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 (R u72 Z2060 72) 103),Z6560,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,Z2835⟩,⟨⟨(R u12 Z472 12),Z4516,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z6012 u68 68),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2247,(R (R Z6811 u68 68) u108 108),Z2247,Z2247⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z722,Z5116,Z722,Z722⟩,⟨Z1628,(R Z6208 u108 108),Z1628,Z1628⟩,⟨(R u16 Z2455 16),(R Z7698 u108 108),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3495⟩,⟨⟨(R u84 (R Z1038 u68 68) 84),Z5433,(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨Z1834,(R Z6422 u108 108),Z1834,Z1834⟩,(R u113 Z2612 113),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1117,Z5527,Z1117,Z1117⟩,⟨Z1924,(R Z6468 u108 108),Z1924,Z1924⟩,(R u84 Z2673 84)⟩,⟨⟨(R u72 Z288 72),Z4314,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1316,(R Z5770 u56 56),Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z6608,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2892⟩,⟨⟨Z554,Z4587,Z554,Z554⟩,⟨(R u93 Z1497 93),Z6065,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),(R Z6852 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3242⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5164,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1727,Z6262,Z1727,Z1727⟩,(R u113 Z2513 113),Z3569⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1155,Z5588,Z1155,Z1155⟩,⟨Z1971,Z6498,Z1971,Z1971⟩,Z2770⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4367,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1358,(R Z5954 u68 68),Z1358,Z1358⟩,⟨Z2180,(R Z6649 u108 108),Z2180,Z2180⟩,(R u124 Z2988 124)⟩,⟨⟨(R u12 Z574 12),(R Z4678 u56 56),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1532 93),Z6118,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2356 109),Z6984,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u84 Z925 84),(R Z5243 u56 56),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1765,Z6360,Z1765,Z1765⟩,(R u49 Z2530 49),Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4147,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,Z5654,Z1203,Z1203⟩,⟨(R u103 Z2026 103),Z6536,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2815⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4471,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1413,(R Z5990 u68 68),Z1413,Z1413⟩,⟨Z2214,Z6694,Z2214,Z2214⟩,(R u124 Z3035 124)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5064,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1583 93),Z6178,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2412 109),(R Z7539 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3359⟩,⟨⟨(R u84 Z1016 84),Z5280,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1822,Z6396,Z1822,Z1822⟩,(R u49 Z2577 49),Z3691⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4207,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5719,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R u103 Z2064 103),Z6572,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2871⟩,⟨⟨Z492,Z4531,Z492,Z492⟩,⟨(R u29 Z1475 29),(R Z6020 u68 68),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2255 12),(R Z6830 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R Z771 u80 80),Z5127,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1654,Z6218,Z1654,Z1654⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7734 u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3501⟩,⟨⟨(R u29 Z1044 29),Z5458,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,Z6430,Z1838,Z1838⟩,(R u113 Z2616 113),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1133,Z5536,Z1133,Z1133⟩,⟨Z1940,Z6476,Z1940,Z1940⟩,(R u49 Z2693 49)⟩,⟨⟨Z292,Z4327,Z292,Z292⟩,⟨Z1327,(R Z5785 u56 56),Z1327,Z1327⟩,⟨Z2150,Z6616,Z2150,Z2150⟩,(R u113 Z2928 113)⟩,⟨⟨Z558,Z4603,Z558,Z558⟩,⟨(R u29 Z1501 29),Z6072,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),(R (R Z6856 u68 68) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3261⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5189 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,Z6270,Z1737,Z1737⟩,(R u113 Z2517 113),Z3578⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,Z5603,Z1167,Z1167⟩,⟨Z1975,(R Z6505 u108 108),Z1975,Z1975⟩,Z2779⟩,⟨⟨(R u103 Z341 103),Z4384,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1364,(R Z5962 u68 68),Z1364,Z1364⟩,⟨(R Z2185 u108 108),Z6658,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3012⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R Z4694 u56 56),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u29 Z1554 29),Z6134,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2362 109),(R Z7157 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3318⟩,⟨⟨Z954,(R Z5254 u56 56),Z954,Z954⟩,⟨(R Z1787 u39 39),Z6368,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2550 113),Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4174 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1228 84),Z5665,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2030,(R Z6542 u108 108),Z2030,Z2030⟩,(R u103 Z2819 103)⟩,⟨⟨(R u65 Z434 65),Z4494,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5998 u68 68),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R Z2236 u108 108),(R Z6766 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5072,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),Z6188,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7635,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3385⟩,⟨⟨(R u84 Z1022 84),(R Z5294 u56 56),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1826,Z6404,Z1826,Z1826⟩,(R u49 Z2588 49),Z3710⟩⟩,⟨⟨⟨Z247,Z4218,Z247,Z247⟩,⟨(R u29 Z1255 29),Z5732,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2069 72),Z6578,(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z2877⟩,⟨⟨(R Z506 u76 76),(R Z4539 u56 56),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1485 93),(R Z6028 u68 68),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2301 45),(R Z6840 u68 68),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z776,Z5138,Z776,Z776⟩,⟨(R Z1658 u80 80),Z6228,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2490 49),Z7742,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3527⟩,⟨⟨(R u93 Z1082 93),Z5464,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,Z6442,Z1856,Z1856⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1142,(R Z5547 u56 56),Z1142,Z1142⟩,⟨Z1947,Z6482,Z1947,Z1947⟩,(R u113 Z2720 113)⟩,⟨⟨Z314,Z4334,Z314,Z314⟩,⟨Z1348,Z5838,Z1348,Z1348⟩,⟨Z2157,(R Z6630 u108 108),Z2157,Z2157⟩,Z2946⟩,⟨⟨(R Z562 u76 76),Z4651,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6082,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2330 45),(R (R Z6865 u68 68) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u62 Z3268 62)⟩,⟨⟨(R Z905 u20 20),(R Z5218 u56 56),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1753,Z6280,Z1753,Z1753⟩,Z2522,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1191,Z5610,Z1191,Z1191⟩,⟨(R u103 Z2013 103),Z6512,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z2784 u126 126)⟩,⟨⟨(R u103 Z346 103),(R Z4406 u56 56),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1383,(R Z5974 u68 68),Z1383,Z1383⟩,⟨Z2197,Z6666,Z2197,Z2197⟩,(R u124 Z3026 124)⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4707,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 Z1564 29),(R Z6142 u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2385 45),Z7352,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3328⟩,⟨⟨(R Z960 u20 20),Z5262,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1800,Z6378,Z1800,Z1800⟩,(R u113 Z2554 113),Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4194,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1234 84),(R Z5698 u56 56),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z6550,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,(R u103 Z2823 103)⟩,⟨⟨Z459,(R Z4499 u56 56),Z459,Z459⟩,⟨(R u124 Z1446 124),(R (R Z6004 u68 68) u108 108),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2240 u108 108),(R Z6778 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z718 u80 80),(R Z5098 u56 56),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1606,Z6198,Z1606,Z1606⟩,⟨(R u16 Z2445 16),(R Z7672 u108 108),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3465⟩,⟨⟨(R u84 Z1030 84),Z5306,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1830,Z6416,Z1830,Z1830⟩,(R u113 Z2602 113),Z3719⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4232,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1286 93),Z5738,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2074 72),Z6586,(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z2882⟩,⟨⟨Z512,Z4554,Z512,Z512⟩,⟨(R u93 Z1489 93),Z6038,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),(R Z6844 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z5143,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6244,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),(R Z7769 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3534⟩,⟨⟨Z1095,(R Z5477 u56 56),Z1095,Z1095⟩,⟨(R (R Z1868 u68 68) u108 108),Z6454,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23229 ok23229)
