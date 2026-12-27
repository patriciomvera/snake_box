import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s28126 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 117657408553027) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 7527082315773431414812) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 9298113881832055013440) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664330421) (lf 7674737355146901635140) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731907717) (lf 954858784151855150) (lf 9731907717) (lf 9731907717)) (node (lf 64325255864357) (lf 7822230222052832739358) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804653068487) (lf 1062934733606715404) (lf 135804653068487) (lf 135804653068487)) (lf 2105599)) (node (node (lf 5570224147) (lf 1144052852273938467) (lf 5570224147) (lf 5570224147)) (node (lf 8389140541) (lf 8265006130714777223212) (lf 8389140541) (lf 8389140541)) (node (lf 942147) (lf 138001863344196) (lf 942147) (lf 942147)) (lf 3227943)) (node (node (lf 1302559) (lf 1144014370574942262) (lf 1302559) (lf 1302559)) (node (lf 127008023044231) (lf 9298167915131978907694) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484325) (lf 7674737322161552801800) (lf 16980484325) (lf 16980484325)) (lf 3195235))) (node (node (node (lf 1597579) (lf 963856087936163868) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 7896071240443822080028) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412365) (lf 9298167931624653324364) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783927) (lf 936857580050448454) (lf 17114783927) (lf 17114783927))) (node (node (lf 42333143932933) (lf 954863182198366262) (lf 42333143932933) (lf 42333143932933)) (node (lf 9002857884217955877012) (lf 8265006123018195828766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 891797948303196180) (lf 1810635) (lf 1810635)) (lf 3219847)) (node (node (lf 12147990677) (lf 783713206245113886) (lf 12147990677) (lf 12147990677)) (node (lf 9298023808193998979228) (lf 9371900847131911159852) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315726437) (lf 138001997692998) (lf 7315726437) (lf 7315726437)) (lf 3408183)) (node (node (lf 1843357) (lf 123154966773838) (lf 1843357) (lf 1843357)) (node (lf 5973352517) (lf 9298077846437966217268) (lf 5973352517) (lf 5973352517)) (node (lf 13503516619794991923246) (lf 140746884317196) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 86866653634590) (lf 10000375941) (lf 10000375941)) (node (lf 3154436111) (lf 9298113862040845713436) (lf 3154436111) (lf 3154436111)) (node (lf 1744981) (lf 9372081014206750490710) (lf 1744981) (lf 1744981)) (node (lf 2097396) (lf 17180721240) (lf 2097396) (lf 2097396))) (node (node (lf 7526974222789667537028) (lf 1135012667535679552) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107986125593821334) (lf 8265105202209998159902) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353237) (lf 891802896575283236) (lf 16980353237) (lf 16980353237)) (lf 3244301)) (node (node (lf 10256632915856606773254) (lf 94567664304172) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819292319) (lf 7084369475098456277038) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 1071971070926241872) (lf 7047274567) (lf 7047274567)) (lf 3375433)) (node (node (lf 29140078338053) (lf 6715326497336932417564) (lf 29140078338053) (lf 29140078338053)) (node (lf 99740291179273090748661770) (lf 9298023804341949300790) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140753462198480) (lf 891795195497594902) (lf 140753462198480) (lf 140753462198480)) (lf 3473789))) (node (node (node (lf 10134560903) (lf 918841537910636588) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 9297933719155262193694) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 1062934733338279944) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445872513899808129212)) (node (node (lf 6420178585566483398790) (lf 139646433083459) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 2056381) (lf 7527082324569524437036) (lf 2056381) (lf 2056381)) (node (lf 23623114840) (lf 1062940781927301158) (lf 23623114840) (lf 23623114840)) (lf 3473693)) (node (node (lf 1237141) (lf 819754097892048948) (lf 1237141) (lf 1237141)) (node (lf 1663171) (lf 7896125293534955274286) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 138004547862632) (lf 16040960235) (lf 16040960235)) (lf 3424599)) (node (node (lf 10847144907794593103878) (lf 7895981168451274506268) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124496039062568972) (lf 9298167919530025418806) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13724936101522781798484) (lf 140748494929956) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 94567664214060)))) (node (node (node (node (lf 286739) (lf 138548129792067) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 9297969746852769595420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523106831) (lf 9371909865326282195008) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826975260727) (lf 8781541999571487998020) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1006739467) (lf 1135014320159031342) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 9371756724247253647390) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 738675560569667598) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249067201)) (node (node (lf 7748434236364146507923) (lf 783712106733486108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009373) (lf 7822338316140471222316) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 1130533261996294212) (lf 1925349) (lf 1925349)) (lf 3178801)) (node (node (lf 1288063580369010702) (lf 963875883037933632) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1035945575395639430) (lf 819754093462863924) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484269) (lf 936823495189987336) (lf 16980484269) (lf 16980484269)) (lf 3211625))) (node (node (node (lf 872488965) (lf 1144000075715338268) (lf 872488965) (lf 872488965)) (node (lf 7315234829) (lf 918820091125661724) (lf 7315234829) (lf 7315234829)) (node (lf 14027432081) (lf 1008922871206674510) (lf 14027432081) (lf 14027432081)) (node (lf 140204310421719) (lf 1062958370959065158) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 112709673787531) (lf 918839882200670272) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424767508531) (lf 7822338308443889827870) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827019) (lf 85222084116500) (lf 1827019) (lf 1827019)) (lf 3293443)) (node (node (lf 14295670933) (lf 918821195066474526) (lf 14295670933) (lf 14295670933)) (node (lf 4362592287) (lf 9298167914032467279916) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 1130534361642156102) (lf 7852630117) (lf 7852630117)) (lf 3359035)) (node (node (lf 1843345) (lf 1008922874427998292) (lf 1843345) (lf 1843345)) (node (lf 7046995977) (lf 1008905279020580916) (lf 7046995977) (lf 7046995977)) (node (lf 16040911023) (lf 140747018534926) (lf 16040911023) (lf 16040911023)) (lf 3228021))) (node (node (node (lf 13221666949) (lf 963857187447791646) (lf 13221666949) (lf 13221666949)) (node (lf 61026049777679) (lf 9298167905236374257692) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972254741) (lf 698139315229851656) (lf 48933972254741) (lf 48933972254741)) (lf 2089211)) (node (node (lf 1171471) (lf 954875276826345539) (lf 1171471) (lf 1171471)) (node (lf 171527639580724) (lf 9372080983420424912926) (lf 171527639580724) (lf 171527639580724)) (node (lf 16980353181) (lf 90170356203556) (lf 16980353181) (lf 16980353181)) (lf 3326223)) (node (node (lf 14429642899) (lf 1135001673762045996) (lf 14429642899) (lf 14429642899)) (node (lf 17114325151) (lf 8264961095818015064110) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 10402725976) (lf 7449927719) (lf 7449927719)) (lf 3457357)) (node (node (lf 10773348927598900822020) (lf 7822131141761518780444) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1053954476615417994) (lf 8265060179407863906358) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7852679219) (lf 7674593222366639472676) (lf 7852679219) (lf 7852679219)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 954857684640227372) (lf 11208351879) (lf 11208351879)) (node (lf 92487031301390908245950482) (lf 7084333437505344225310) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 140746616168456) (lf 1761367) (lf 1761367)) (lf 1720444884832141374)) (node (node (lf 783713206245908614) (lf 1008922877850550356) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 2056383) (lf 9297969755648862617644) (lf 2056383) (lf 2056383)) (node (lf 15101321425) (lf 138001863180344) (lf 15101321425) (lf 15101321425)) (lf 3408159)) (node (node (lf 237595) (lf 954862086713409588) (lf 237595) (lf 237595)) (node (lf 5167947781) (lf 954858784151945262) (lf 5167947781) (lf 5167947781)) (node (lf 1941613) (lf 17181925480) (lf 1941613) (lf 1941613)) (lf 3440987)) (node (node (lf 15503581351) (lf 6641611578635998052380) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871693) (lf 7822338327135587500096) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662549) (lf 891803991590617126) (lf 16443662549) (lf 16443662549)) (lf 107214061830190)))) (node (node (node (node (lf 1138821) (lf 711654507528044572) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 819740899323330588) (lf 11745452171) (lf 11745452171)) (node (lf 61028197523471) (lf 963882476215320652) (lf 61028197523471) (lf 61028197523471)) (node (lf 13798732086116386390102) (lf 1153035866970128452) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 9597722763) (lf 954862082686615587) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573477) (lf 7896026205547059920926) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401685) (lf 936833944174329870) (lf 5973401685) (lf 5973401685)) (lf 17249050817)) (node (node (lf 46732801187861) (lf 918820095554846748) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 954857684640317484) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 140750642962500) (lf 1892547) (lf 1892547)) (lf 3195187)) (node (node (lf 14966579343) (lf 112159850348620) (lf 14966579343) (lf 14966579343)) (node (lf 7047012421) (lf 864790089736650804) (lf 7047012421) (lf 7047012421)) (node (lf 130307497500845) (lf 140746616012808) (lf 130307497500845) (lf 130307497500845)) (lf 3195245))) (node (node (node (lf 4630618117) (lf 783713199668355102) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674276) (lf 9298077833243826683932) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 1144031961552699470) (lf 5839167571) (lf 5839167571)) (node (lf 140204310192311) (lf 1071965570348154950) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 95117487743109) (lf 107215269249088) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424633258007) (lf 954849988058923038) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056403) (lf 738675561106538518) (lf 2056403) (lf 2056403)) (lf 3482023)) (node (node (lf 117110136283269) (lf 1008893187614048286) (lf 117110136283269) (lf 117110136283269)) (node (lf 8523341879) (lf 7084360467899201519662) (lf 8523341879) (lf 8523341879)) (node (lf 16443613413) (lf 140750776918086) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 319523) (lf 1135024763506229334) (lf 319523) (lf 319523)) (node (lf 7047159817) (lf 9371900851529957670964) (lf 7047159817) (lf 7047159817)) (node (lf 1144045712696983726) (lf 882786896731209748) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3309943))) (node (node (node (lf 1543577607) (lf 1144001175226966046) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260774) (lf 6641602572536254922782) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544182333624451366932) (lf 891797947497889800) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1711436586065756268)) (node (node (lf 43432789794823) (lf 1135019264605519939) (lf 43432789794823) (lf 43432789794823)) (node (lf 516123) (lf 783720898397323308) (lf 516123) (lf 516123)) (node (lf 15101321375) (lf 140748495478820) (lf 15101321375) (lf 15101321375)) (lf 3162391)) (node (node (lf 12282159239) (lf 864786795630952494) (lf 12282159239) (lf 12282159239)) (node (lf 140750441922748) (lf 864786791201767470) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911047) (lf 130852286480472) (lf 16040911047) (lf 16040911047)) (lf 3457359)) (node (node (lf 12148056197) (lf 9371657643955939688476) (lf 12148056197) (lf 12148056197)) (node (lf 44535388921869) (lf 963870381587415094) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577880275) (lf 882795693897973796) (lf 16577880275) (lf 16577880275)) (lf 3539327))) (node (node (node (lf 13356032135) (lf 1144008871808360492) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 7895990176750040891422) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 76974068793356) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099734106302)) (node (node (lf 14026940559) (lf 1008923970718318659) (lf 14026940559) (lf 14026940559)) (node (lf 1400987) (lf 7822239236948668891180) (lf 1400987) (lf 1400987)) (node (lf 17248821469) (lf 129752774836280) (lf 17248821469) (lf 17248821469)) (lf 3522847)) (node (node (lf 1269907) (lf 1144013271063314484) (lf 1269907) (lf 1269907)) (node (lf 1026937276964839618) (lf 1144009971320078382) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 68726792429613) (lf 140753998143606) (lf 68726792429613) (lf 68726792429613)) (lf 3318163)) (node (node (lf 127005875364007) (lf 783712102304301084) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960629957) (lf 9371864829330008408128) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980549861) (lf 891820483057057848) (lf 16980549861) (lf 16980549861)) (lf 100065222352950)))) (node (node (node (node (lf 1204359) (lf 819740898585133084) (lf 1204359) (lf 1204359)) (node (lf 3020251173) (lf 9371765730346996776988) (lf 3020251173) (lf 3020251173)) (node (lf 12322920481182758518798) (lf 8265096220299510841420) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577880279) (lf 140750642413636) (lf 16577880279) (lf 16577880279))) (node (node (lf 1155085) (lf 1008913530995081268) (lf 1155085) (lf 1155085)) (node (lf 846776247694688404) (lf 7527136360068471586846) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1007699) (lf 1062934733740933134) (lf 1007699) (lf 1007699)) (lf 2105537)) (node (node (lf 14295408787) (lf 1008892088102420508) (lf 14295408787) (lf 14295408787)) (node (lf 16980091061) (lf 1144008871808450604) (lf 16980091061) (lf 16980091061)) (node (lf 1990851) (lf 1130517868967493702) (lf 1990851) (lf 1990851)) (lf 3424565)) (node (node (lf 1581215) (lf 1135019265948090444) (lf 1581215) (lf 1581215)) (node (lf 5436399625) (lf 9371810779537410097204) (lf 5436399625) (lf 5436399625)) (node (lf 69826438324303) (lf 891789697939456012) (lf 69826438324303) (lf 69826438324303)) (lf 3211631))) (node (node (node (lf 9463472261) (lf 819741998096760862) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763625100) (lf 1008892084881047580) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309215443) (lf 9371909876321398472788) (lf 16309215443) (lf 16309215443)) (node (lf 17181884660) (lf 114356189331536) (lf 17181884660) (lf 17181884660))) (node (node (lf 112710479093893) (lf 963875879145463872) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968320663) (lf 1144001175227056158) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 1062934734277804054) (lf 15101305045) (lf 15101305045)) (lf 3211529)) (node (node (lf 47830836371475) (lf 810742500590780460) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953575607) (lf 7896017207143898185774) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 114359612014672) (lf 16443547813) (lf 16443547813)) (lf 3506497)) (node (node (lf 1368227) (lf 1144052853481914492) (lf 1368227) (lf 1368227)) (node (lf 7181279307) (lf 7527136373262611120182) (lf 7181279307) (lf 7181279307)) (node (lf 17248919761) (lf 81370840498196) (lf 17248919761) (lf 17248919761)) (lf 3219847))) (node (node (node (lf 2617368583) (lf 878301994438541356) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 774706002561171486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 74775045799944) (lf 121510330671253) (lf 121510330671253)) (lf 139104664527037)) (node (node (lf 96216999387275) (lf 123151745400899) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564861) (lf 9297942734051098345516) (lf 1564861) (lf 1564861)) (node (lf 1144037465621446814) (lf 936839992360697894) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3326231)) (node (node (lf 118208171532435) (lf 963865987433283630) (lf 118208171532435) (lf 118208171532435)) (node (lf 614467) (lf 9298023799943902789678) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 17181139032) (lf 15503777959) (lf 15503777959)) (lf 3424597)) (node (node (lf 125906229502117) (lf 7084324429206577840156) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928820162573) (lf 9298113876334496874550) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007157) (lf 936838888352776228) (lf 2007157) (lf 2007157)) (lf 85771571191836))) (node (node (node (lf 9731907719) (lf 878307492130979886) (lf 9731907719) (lf 9731907719)) (node (lf 31339638579221) (lf 6715425577628246376478) (lf 31339638579221) (lf 31339638579221)) (node (lf 12617969311018801217558) (lf 85221547114508) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 17249067261)) (node (node (lf 936828446616682632) (lf 1135030259721961539) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548349) (lf 7527136367765052981292) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 1130512371275055172) (lf 827427) (lf 827427)) (lf 3260709)) (node (node (lf 1279055281468424204) (lf 954863186225037366) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8412670172895966150788) (lf 9371900848231422787630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726093) (lf 7674728314962298044424) (lf 15906726093) (lf 15906726093)) (lf 3490145)) (node (node (lf 1360036) (lf 9297942725255005323292) (lf 1360036) (lf 1360036)) (node (lf 8117504253868195217548) (lf 1135012667535769664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443547829) (lf 108858631045176) (lf 16443547829) (lf 16443547829)) (lf 9664315459))))) (node (node (node (node (node (lf 548871) (lf 123154966773827) (lf 548871) (lf 548871)) (node (lf 3154485291) (lf 810733700068573212) (lf 3154485291) (lf 3154485291)) (node (lf 61028331806795) (lf 9371900858127027437632) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298262528114529304756) (lf 891820484265033796) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1122437) (lf 1008901980485607470) (lf 1122437) (lf 1122437)) (node (lf 64325255864341) (lf 7896017198347805163550) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 1071941932861472780) (lf 135804116066455) (lf 135804116066455)) (lf 17249067233)) (node (node (lf 12013707411) (lf 1144052852273938499) (lf 12013707411) (lf 12013707411)) (node (lf 4094074925) (lf 9298023798844391161900) (lf 4094074925) (lf 4094074925)) (node (lf 548899) (lf 107762542248004) (lf 548899) (lf 548899)) (lf 3260711)) (node (node (lf 34636696838159) (lf 918839886764146752) (lf 34636696838159) (lf 34636696838159)) (node (lf 126458200121538) (lf 9371954891426951331886) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906676941) (lf 891787498916200456) (lf 15906676941) (lf 15906676941)) (lf 3228003))) (node (node (node (lf 1597587) (lf 1008892084880957468) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 8265006121918684200988) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223439) (lf 9371954907919625748556) (lf 6510223439) (lf 6510223439)) (node (lf 16577781975) (lf 936857581124190278) (lf 16577781975) (lf 16577781975))) (node (node (lf 42334217805837) (lf 963870381587324982) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675319459988) (lf 9298023791147809767454) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056413) (lf 1130512368053829652) (lf 2056413) (lf 2056413)) (lf 3227907)) (node (node (lf 14295474325) (lf 810734804009386014) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 8265105209906579554348) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 1062958374113345606) (lf 7852597349) (lf 7852597349)) (lf 3424567)) (node (node (lf 15100780689) (lf 138548129792078) (lf 15100780689) (lf 15100780689)) (node (lf 7047094341) (lf 9371864822732938641460) (lf 7047094341) (lf 7047094341)) (node (lf 17114718443) (lf 140746884448268) (lf 17114718443) (lf 17114718443)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 107212987547678) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 9371900838335818137628) (lf 7449468967) (lf 7449468967)) (node (lf 64327403610195) (lf 9372081019704308629600) (lf 64327403610195) (lf 64327403610195)) (node (lf 1024123) (lf 140753326932056) (lf 1024123) (lf 1024123))) (node (node (lf 7527046280383705464964) (lf 1144019866924638272) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1107989974220062870) (lf 9298122870339612098590) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832803997) (lf 1130512369127571492) (lf 14832803997) (lf 14832803997)) (lf 3293453)) (node (node (lf 10256777044238822162438) (lf 954857688666898476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17114325175) (lf 819750794927980590) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 1130537660848177232) (lf 7047274535) (lf 7047274535)) (lf 3244363)) (node (node (lf 55528894341157) (lf 7084261378811794538524) (lf 55528894341157) (lf 55528894341157)) (node (lf 15772262603) (lf 9371810780636921724982) (lf 15772262603) (lf 15772262603)) (node (lf 17181819088) (lf 891795196571336726) (lf 17181819088) (lf 17181819088)) (lf 3506557))) (node (node (node (lf 11208302727) (lf 94568939372588) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 9371720695450234617886) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 1071941932593037320) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9335178535360133824700)) (node (node (lf 711647915559436422) (lf 963886874261880899) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1564851) (lf 810742496161595436) (lf 1564851) (lf 1564851)) (node (lf 23623114832) (lf 1071947981182058534) (lf 23623114832) (lf 23623114832)) (lf 3490077)) (node (node (lf 1237129) (lf 864790094165835828) (lf 1237129) (lf 1237129)) (node (lf 1728707) (lf 8265060175009817395246) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 130852286480488) (lf 15906726091) (lf 15906726091)) (lf 3539287)) (node (node (lf 10847144912192639614982) (lf 8264916049926136627228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124497688531337228) (lf 9371954895824997842998) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13724936101522781798452) (lf 7305793449980110340134) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 107213927612460)))) (node (node (node (node (lf 548883) (lf 139647641436227) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 9371756723147742019612) (lf 11745468587) (lf 11745468587)) (node (lf 61028331806735) (lf 9298167925027583557696) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826975162455) (lf 1153030369411907652) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5033271307) (lf 864790088998453300) (lf 5033271307) (lf 5033271307)) (node (lf 93091568025198314593337364) (lf 7527091324072197799966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 747682759824424974) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304358772929)) (node (node (lf 1220629) (lf 810733704497758236) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 7896125292435443646508) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1071964473856475204) (lf 1990885) (lf 1990885)) (lf 3211569)) (node (node (lf 10551816850382935736334) (lf 1008911879311720512) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1035945575395639430) (lf 7822239241346715402292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906480301) (lf 936823496263729160) (lf 15906480301) (lf 15906480301)) (lf 3228009))) (node (node (node (lf 2483101701) (lf 774708756708950046) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 7822338307344378200092) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206673) (lf 1135023662652096590) (lf 15101206673) (lf 15101206673)) (node (lf 140204310421687) (lf 1071965570348023878) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 95118293049483) (lf 918841539252813888) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772698647) (lf 8265060166213724373022) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 137998642249748) (lf 2056415) (lf 2056415)) (lf 3318163)) (node (node (lf 99516339626117) (lf 86871082909726) (lf 99516339626117) (lf 99516339626117)) (node (lf 8523358271) (lf 9371954890327439704108) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 1130537660177088582) (lf 7315693637) (lf 7315693637)) (lf 3391803)) (node (node (lf 1843393) (lf 1135023663994601556) (lf 1843393) (lf 1843393)) (node (lf 7047159889) (lf 1135006070466002996) (lf 7047159889) (lf 7047159889)) (node (lf 17114718383) (lf 7674584206371291693076) (lf 17114718383) (lf 17114718383)) (lf 3211639))) (node (node (node (lf 13221798021) (lf 1008893184392585246) (lf 13221798021) (lf 13221798021)) (node (lf 131404458746023) (lf 9371954881531346681884) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610133) (lf 738675560167014408) (lf 64327403610133) (lf 64327403610133)) (lf 2056435)) (node (node (lf 25840603750411) (lf 963882476215304259) (lf 25840603750411) (lf 25840603750411)) (node (lf 516157) (lf 6641611587432091074604) (lf 516157) (lf 516157)) (node (lf 9298167940976408625308) (lf 137999715991588) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3195157)) (node (node (lf 10671546503) (lf 1144008873016803372) (lf 10671546503) (lf 10671546503)) (node (lf 9371810785588483047582) (lf 9297978763947629002798) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7986798631) (lf 16845176920) (lf 7986798631) (lf 7986798631)) (lf 3490125)) (node (node (lf 12148121765) (lf 7895918118056491204636) (lf 12148121765) (lf 12148121765)) (node (lf 1679437) (lf 9298077847537477845046) (lf 1679437) (lf 1679437)) (node (lf 7986896979) (lf 936838887815708708) (lf 7986896979) (lf 7986896979)) (lf 3408255))) (node (node (node (lf 13355835527) (lf 1008900885470511148) (lf 13355835527) (lf 13355835527)) (node (lf 12282405043) (lf 7527055295275178770462) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254355) (lf 698136016963354636) (lf 65426915254355) (lf 65426915254355)) (lf 1720444884832075838)) (node (node (lf 783713206178758790) (lf 1135023662652096579) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466539) (lf 9371756731943835041836) (lf 1466539) (lf 1466539)) (node (lf 17248821471) (lf 138001997414456) (lf 17248821471) (lf 17248821471)) (lf 3440927)) (node (node (lf 253979) (lf 963869285968166964) (lf 253979) (lf 253979)) (node (lf 97926681115943859833552900) (lf 963865983540903982) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792478797) (lf 1071986464089030764) (lf 68726792478797) (lf 68726792478797)) (lf 3473755)) (node (node (lf 12282290311) (lf 6715398554930970476572) (lf 12282290311) (lf 12282290311)) (node (lf 130306155323589) (lf 7896125303430559924288) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662517) (lf 891803992664358950) (lf 16443662517) (lf 16443662517)) (lf 98965710602275)))) (node (node (node (node (lf 1204357) (lf 783715955829489692) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 7822239228152575868956) (lf 15772016811) (lf 15772016811)) (node (lf 12322920481182758551622) (lf 1008918473160114252) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13798732086116386390070) (lf 107759119564868) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 13624254603) (lf 954862082686738484) (lf 13624254603) (lf 13624254603)) (node (lf 103915996881045) (lf 8264961087021922041886) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288983) (lf 85221681332238) (lf 6510288983) (lf 6510288983)) (lf 17249050849)) (node (node (lf 10182981059645083369476) (lf 85771571281948) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980123837) (lf 963864884029276204) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 140750642700356) (lf 1892515) (lf 1892515)) (lf 3277107)) (node (node (lf 8191210140077751713934) (lf 954875280852942924) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4765294601) (lf 7822284277342989189172) (lf 4765294601) (lf 4765294601)) (node (lf 139104127393965) (lf 7305793435686459179020) (lf 139104127393965) (lf 139104127393965)) (lf 3244397))) (node (node (node (lf 2483200005) (lf 783713201077731358) (lf 2483200005) (lf 2483200005)) (node (lf 1062944631225090188) (lf 9371864809538799108124) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 1144037459110920270) (lf 14430150867) (lf 14430150867)) (node (lf 9372058511608756486326) (lf 1098987168515031110) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 112709673787525) (lf 954868679756480547) (lf 112709673787525) (lf 112709673787525)) (node (lf 93694038668630720082395158) (lf 963857187447881758) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728667) (lf 891795194289283094) (lf 1728667) (lf 1728667)) (lf 3514795)) (node (node (lf 7822230220957683957892) (lf 1134993977180651550) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243487) (lf 7527082325669036064814) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 140754334302278) (lf 15906676933) (lf 15906676933)) (lf 3375425)) (node (node (lf 352291) (lf 1144031962760986710) (lf 352291) (lf 352291)) (node (lf 12101460473105837752328) (lf 9298167918430513791028) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 17248936173) (lf 882786897804951572) (lf 17248936173) (lf 17248936173)) (lf 3342711))) (node (node (node (lf 2617319431) (lf 783720904101576748) (lf 2617319431) (lf 2617319431)) (node (lf 1071952929991475342) (lf 6715389548831227346974) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308436063486623764) (lf 1130512367248523272) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 14020088513050675347516)) (node (node (lf 43433863667727) (lf 1144026463994478659) (lf 43433863667727) (lf 43433863667727)) (node (lf 1007679) (lf 7822203208151649861676) (lf 1007679) (lf 1007679)) (node (lf 17114587351) (lf 882796796832153638) (lf 17114587351) (lf 17114587351)) (lf 3211543)) (node (node (lf 14429642887) (lf 918829991159496750) (lf 14429642887) (lf 14429642887)) (node (lf 1597507) (lf 7822284274044454305838) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 134148673929304) (lf 16040911015) (lf 16040911015)) (lf 3539279)) (node (node (lf 15369412773) (lf 6420241642551826022428) (lf 15369412773) (lf 15369412773)) (node (lf 59928551710733) (lf 1008906378532208694) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 7674737337554715590692) (lf 16577880243) (lf 16577880243)) (lf 107213926793251))) (node (node (node (lf 7305658333200028598407) (lf 1144021519279570988) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308953267) (lf 8264925058224903012382) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 882790748511567884) (lf 65426915254295) (lf 65426915254295)) (lf 9445881521099733975230)) (node (node (lf 9731940489) (lf 1008923977362178134) (lf 9731940489) (lf 9731940489)) (node (lf 2056363) (lf 8264961094718503436332) (lf 2056363) (lf 2056363)) (node (lf 17248821457) (lf 138005084799032) (lf 17248821457) (lf 17248821457)) (lf 3178789)) (node (node (lf 1269899) (lf 864791193677463606) (lf 1269899) (lf 1269899)) (node (lf 954875284410613892) (lf 7896161322331974303790) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 68726792233005) (lf 1152998479547695112) (lf 68726792233005) (lf 68726792233005)) (lf 3375457)) (node (node (lf 8486322024707295297670) (lf 7822203199355556839452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 954868679756595264) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980549845) (lf 107758045659192) (lf 16980549845) (lf 16980549845)) (lf 105562780491840)))) (node (node (node (node (lf 1335431) (lf 85767142006812) (lf 1335431) (lf 1335431)) (node (lf 3020251149) (lf 7527136358968959959068) (lf 3020251149) (lf 3020251149)) (node (lf 12322920480632667160590) (lf 9298113888429124780108) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16577880247) (lf 1062957271447568452) (lf 16577880247) (lf 16577880247))) (node (node (lf 24740957888523) (lf 1135006070465912884) (lf 24740957888523) (lf 24740957888523)) (node (lf 1098981675319574692) (lf 864777995108745246) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1558312546783019034) (lf 1071941932995690510) (lf 1558312546783019034) (lf 1558312546783019034)) (lf 3162371)) (node (node (lf 99516339626131) (lf 1134992877669023772) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992669) (lf 7896161321232462676012) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 108862053744710) (lf 1990819) (lf 1990819)) (lf 3473717)) (node (node (lf 1843359) (lf 1144026465202847820) (lf 1843359) (lf 1843359)) (node (lf 7047159879) (lf 7822338320538517733428) (lf 7047159879) (lf 7047159879)) (node (lf 69826438324271) (lf 891789699013197836) (lf 69826438324271) (lf 69826438324271)) (lf 3244399))) (node (node (node (lf 10000343173) (lf 864777994370547742) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 1134992876326469660) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 9371954912317672259668) (lf 14430134419) (lf 14430134419)) (node (lf 17181884660) (lf 140751447720016) (lf 17181884660) (lf 17181884660))) (node (node (lf 112711552835717) (lf 1008911876090257472) (lf 112711552835717) (lf 112711552835717)) (node (lf 855784546461073558) (lf 8265096195010743402526) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305037) (lf 1130534358420930582) (lf 15101305037) (lf 15101305037)) (lf 3227913)) (node (node (lf 30238650327047) (lf 819749699845537836) (lf 30238650327047) (lf 30238650327047)) (node (lf 12953575599) (lf 8264952088618760306734) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 138002668781648) (lf 15369543845) (lf 15369543845)) (lf 3522881)) (node (node (lf 1400995) (lf 6346391615862070296604) (lf 1400995) (lf 1400995)) (node (lf 5167996939) (lf 864791189248278582) (lf 5167996939) (lf 5167996939)) (node (lf 140753462198480) (lf 7674584207470803320854) (lf 140753462198480) (lf 140753462198480)) (lf 3375485))) (node (node (node (lf 2617434119) (lf 864785690750451747) (lf 2617434119) (lf 2617434119)) (node (lf 4362461229) (lf 7822194193255813709854) (lf 4362461229) (lf 4362461229)) (node (lf 134704470204565) (lf 137997836812296) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513900345131228)) (node (node (lf 96216999387271) (lf 123158389325902) (lf 96216999387271) (lf 96216999387271)) (node (lf 1548467) (lf 9371729710346070769708) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 137999850078246) (lf 1843297) (lf 1843297)) (lf 3375389)) (node (node (lf 100615985488007) (lf 1008901983707070510) (lf 100615985488007) (lf 100615985488007)) (node (lf 680003) (lf 9371810776238875213870) (lf 680003) (lf 680003)) (node (lf 197919140266084) (lf 17180876888) (lf 197919140266084) (lf 197919140266084)) (lf 3490133)) (node (node (lf 8412526040113556504708) (lf 7527046286976412385308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928551661581) (lf 9371900852629469298742) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329415253) (lf 936838889426518052) (lf 68727329415253) (lf 68727329415253)) (lf 86871082819614))) (node (node (node (lf 9731907719) (lf 918829992434565166) (lf 9731907719) (lf 9731907719)) (node (lf 64325255864371) (lf 7084360459103108497438) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104419557713788950) (lf 137998105247756) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 17249067261)) (node (node (lf 1543675923) (lf 1135030264486920288) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 864785691690139692) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 936856485035114564) (lf 843843) (lf 843843)) (lf 3309861)) (node (node (lf 10478020865789331144716) (lf 963870385479794742) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 882780299661443080) (lf 15906726061) (lf 15906726061)) (lf 3514795)) (node (node (lf 11141415048) (lf 9371729701549977747484) (lf 11141415048) (lf 11141415048)) (node (lf 8707800064226900869260) (lf 1144019866924728384) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443416757) (lf 140750776483896) (lf 16443416757) (lf 16443416757)) (lf 13087408206))))) (node (node (node (node (node (lf 155659) (lf 123158389719136) (lf 155659) (lf 155659)) (node (lf 3020251147) (lf 7822230220953321111580) (lf 3020251147) (lf 3020251147)) (node (lf 44535523139599) (lf 8265105220901695832128) (lf 44535523139599) (lf 44535523139599)) (node (lf 2023543) (lf 891820485338775620) (lf 2023543) (lf 2023543))) (node (node (lf 1187977) (lf 1135002771930857507) (lf 1187977) (lf 1187977)) (node (lf 64324987297813) (lf 8264952079822667284510) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 140747891376140) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17249067201)) (node (node (lf 14161207443) (lf 711654512695427100) (lf 14161207443) (lf 14161207443)) (node (lf 4094074909) (lf 9371810775139363586092) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 138001863475268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326247)) (node (node (lf 1288046537603203086) (lf 105562780581952) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 117661100425350) (lf 9372080992216517935150) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906676909) (lf 891787499989942280) (lf 15906676909) (lf 15906676909)) (lf 3260771))) (node (node (node (lf 7158066364012550996100) (lf 1008913529384468508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020201997) (lf 9298023790048298139676) (lf 3020201997) (lf 3020201997)) (node (lf 6510223437) (lf 9372081008709192351820) (lf 6510223437) (lf 6510223437)) (node (lf 16577781943) (lf 1153035867104346182) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887797121270128132100) (lf 1008906378532118582) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1499191) (lf 9371810767442782191646) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 85222083985428) (lf 1810587) (lf 1810587)) (lf 3260675)) (node (node (lf 12147925125) (lf 819742003264143390) (lf 12147925125) (lf 12147925125)) (node (lf 4362592311) (lf 9298122878036193493036) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 1130533262130511942) (lf 7047258181) (lf 7047258181)) (lf 3178809)) (node (node (lf 15101075613) (lf 139647641436238) (lf 15101075613) (lf 15101075613)) (node (lf 7047159877) (lf 954862082686828596) (lf 7047159877) (lf 7047159877)) (node (lf 16040943791) (lf 882783598196326414) (lf 16040943791) (lf 16040943791)) (lf 3178869))) (node (node (node (lf 13221601413) (lf 954849988058832926) (lf 13221601413) (lf 13221601413)) (node (lf 7449468943) (lf 9298122869240100470812) (lf 7449468943) (lf 7449468943)) (node (lf 64327135158293) (lf 698134917183275016) (lf 64327135158293) (lf 64327135158293)) (node (lf 1040507) (lf 140753461166168) (lf 1040507) (lf 1040507))) (node (node (lf 7527046286980976582794) (lf 1144021520621748288) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076653868811560468630) (lf 9298167906335885885470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353229) (lf 90170356072484) (lf 16980353229) (lf 16980353229)) (lf 3162383)) (node (node (lf 10671546515) (lf 963864887921655852) (lf 10671546515) (lf 10671546515)) (node (lf 12819226783) (lf 7822239238048180518958) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 140751447654427) (lf 7986864231) (lf 7986864231)) (lf 3293515)) (node (node (lf 10773348927599370608674) (lf 7526983236581629083676) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13758980235) (lf 918834384776822838) (lf 13758980235) (lf 13758980235)) (node (lf 17181802704) (lf 82470352125974) (lf 17181802704) (lf 17181802704)) (lf 3539325))) (node (node (node (lf 13355786375) (lf 107213927071788) (lf 13355786375) (lf 13355786375)) (node (lf 3557187603) (lf 6641611579735509680158) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 1130537656016338952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2089087)) (node (node (lf 783705509597364358) (lf 963886881576763476) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564843) (lf 7822230229749414133804) (lf 1564843) (lf 1564843)) (node (lf 193520556769360) (lf 140748629434406) (lf 193520556769360) (lf 193520556769360)) (lf 3522845)) (node (node (lf 1220745) (lf 918833289694380084) (lf 1220745) (lf 1220745)) (node (lf 1613893) (lf 9298077843139431333934) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 138004682096744) (lf 16040943819) (lf 16040943819)) (lf 3359067)) (node (node (lf 12282355879) (lf 9297933718055750565916) (lf 12282355879) (lf 12282355879)) (node (lf 130305886871749) (lf 9372080996614564446262) (lf 130305886871749) (lf 130305886871749)) (node (lf 13724904574675183108148) (lf 882796792335859750) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 95668451541038)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139651064135806) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 7084369465202851627036) (lf 11611234443) (lf 11611234443)) (node (lf 43435743043599) (lf 9371954901322555981888) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826975162423) (lf 936856480538820676) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5033287691) (lf 878307492533633076) (lf 5033287691) (lf 5033287691)) (node (lf 93091568025196665124454420) (lf 819741998834958366) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108007568553853078) (lf 882790748645785614) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105597)) (node (node (lf 46731190509587) (lf 819740903752515612) (lf 46731190509587) (lf 46731190509587)) (node (lf 8389107741) (lf 8265060173910305767468) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 1130534361507938372) (lf 1876163) (lf 1876163)) (lf 3244337)) (node (node (lf 10671546511) (lf 1135012668878323776) (lf 10671546511) (lf 10671546511)) (node (lf 5436399685) (lf 9297978767246163886132) (lf 5436399685) (lf 5436399685)) (node (lf 139104127590605) (lf 74773770731528) (lf 139104127590605) (lf 139104127590605)) (lf 3342697))) (node (node (node (lf 1409392645) (lf 774706001822973982) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 7896125283639350624284) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329734800) (lf 1008923970718318670) (lf 123159329734800) (lf 123159329734800)) (node (lf 140204310323415) (lf 140750776631366) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 112710479093899) (lf 105558351282211) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508519) (lf 9298077834343338311710) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 1071941933398343700) (lf 1826971) (lf 1826971)) (lf 3416479)) (node (node (lf 117108525670533) (lf 954849992085504030) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309039) (lf 9372080991117006307372) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 1130538759688732742) (lf 7315693605) (lf 7315693605)) (lf 3506491)) (node (node (lf 1008911880251736208) (lf 1144030863249358932) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 5973352457) (lf 1144013269854961716) (lf 5973352457) (lf 5973352457)) (node (lf 140203773485231) (lf 738671708655091732) (lf 140203773485231) (lf 140203773485231)) (lf 3252619))) (node (node (node (lf 1105927) (lf 1008913529518686238) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 9372080982320913285148) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 882790748243132424) (lf 64327135043605) (lf 64327135043605)) (lf 2056427)) (node (node (lf 43432789794827) (lf 1008918477656555596) (lf 43432789794827) (lf 43432789794827)) (node (lf 499739) (lf 6715398563727063498796) (lf 499739) (lf 499739)) (node (lf 15101321431) (lf 1062939682415673380) (lf 15101321431) (lf 15101321431)) (lf 3277077)) (node (node (lf 12282224791) (lf 810743600102408238) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 9371765740242601426990) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 129752774836312) (lf 6912794663) (lf 6912794663)) (lf 3359055)) (node (node (lf 11611185285) (lf 8264852999531353325596) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921925) (lf 9371864823832450269238) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577896691) (lf 7305793448880598712356) (lf 16577896691) (lf 16577896691)) (lf 3473791))) (node (node (node (lf 11208417415) (lf 1008900880973979692) (lf 11208417415) (lf 11208417415)) (node (lf 12148170899) (lf 783713201815928862) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 738675560435449868) (lf 48934106587159) (lf 48934106587159)) (lf 14093884496544902529086)) (node (node (lf 9731956873) (lf 1144030862041055267) (lf 9731956873) (lf 9731956873)) (node (lf 1466523) (lf 7084369473998944649260) (lf 1466523) (lf 1466523)) (node (lf 141302345474257) (lf 16845045816) (lf 141302345474257) (lf 141302345474257)) (lf 3473695)) (node (node (lf 1286299) (lf 1008905282241953844) (lf 1286299) (lf 1286299)) (node (lf 125908377247941) (lf 1008901980485697582) (lf 125908377247941) (lf 125908377247941)) (node (lf 68726792478765) (lf 1130537662727225452) (lf 68726792478765) (lf 68726792478765)) (lf 3490139)) (node (node (lf 15503646887) (lf 7084333436405832597532) (lf 15503646887) (lf 15503646887)) (node (lf 114912724033677) (lf 8265060184905422045248) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104664576213) (lf 91266445148198) (lf 139104664576213) (lf 139104664576213)) (lf 98965710725172)))) (node (node (node (node (lf 1597573) (lf 783712101566103580) (lf 1597573) (lf 1597573)) (node (lf 15771984011) (lf 7896026204447548293148) (lf 15771984011) (lf 15771984011)) (node (lf 12322785372643846045710) (lf 1144026463994495052) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13798700558169410289718) (lf 1062957271447437380) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13624270987) (lf 963869282075697204) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460773) (lf 9297978755151535980574) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288981) (lf 85221681463310) (lf 6510288981) (lf 6510288981)) (lf 17249050817)) (node (node (lf 10537312403) (lf 954848892573876252) (lf 10537312403) (lf 10537312403)) (node (lf 12685058221) (lf 1008900880974069804) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 140754334285892) (lf 1990891) (lf 1990891)) (lf 3375413)) (node (node (lf 1302685) (lf 963882480107700300) (lf 1302685) (lf 1302685)) (node (lf 5973352519) (lf 8265006135112823734324) (lf 5973352519) (lf 5973352519)) (node (lf 9298226494919463764140) (lf 882782498684698636) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309933))) (node (node (node (lf 4630683653) (lf 810734798842003486) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674252) (lf 954848888547295260) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309199059) (lf 8265105231896812109908) (lf 16309199059) (lf 16309199059)) (node (lf 17249001717) (lf 140750776762438) (lf 17249001717) (lf 17249001717))) (node (node (lf 112711552868493) (lf 954868679756505152) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407855654) (lf 1008893184392675358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1663131) (lf 1130512368188047382) (lf 1663131) (lf 1663131)) (lf 3547567)) (node (node (lf 1237015) (lf 1144001176435408926) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 810743595673223214) (lf 8523341871) (lf 8523341871)) (node (lf 15906676901) (lf 114359611883600) (lf 15906676901) (lf 15906676901)) (lf 3408193)) (node (node (lf 417827) (lf 1135030261064368224) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 9371954894725486215220) (lf 1663051) (lf 1663051)) (node (lf 16040960209) (lf 891794095985967124) (lf 16040960209) (lf 16040960209)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 878297596391964716) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 7084324430306089467934) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308434414017740820) (lf 936833943771676680) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1711436586065756220)) (node (node (lf 9961448981879698046982) (lf 116553870327875) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 417835) (lf 7895990184446622285868) (lf 417835) (lf 417835)) (node (lf 14967038111) (lf 891803996086911014) (lf 14967038111) (lf 14967038111)) (lf 3277079)) (node (node (lf 14429905047) (lf 95667175931950) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 7896071250339426730030) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 138005084799064) (lf 16577781959) (lf 16577781959)) (lf 3375445)) (node (node (lf 15369281669) (lf 6641602571436743295004) (lf 15369281669) (lf 15369281669)) (node (lf 59928820162629) (lf 1144014369366589494) (lf 59928820162629) (lf 59928820162629)) (node (lf 16309182643) (lf 891802892078989348) (lf 16309182643) (lf 16309182643)) (lf 107214463729699))) (node (node (node (lf 1122313) (lf 810743593928343587) (lf 1122313) (lf 1122313)) (node (lf 8929043885775664726162) (lf 9297942726354516951070) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003799) (lf 891797947766325260) (lf 65426781003799) (lf 65426781003799)) (lf 9445881521099197104318)) (node (node (lf 14026940557) (lf 1135024762163740739) (lf 14026940557) (lf 14026940557)) (node (lf 2056347) (lf 9297978762848117375020) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942032) (lf 17180876856) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195173)) (node (node (lf 1286173) (lf 918834389206007862) (lf 1286173) (lf 1286173)) (node (lf 1026932878448541828) (lf 8265096203806836424750) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429720636300764741676) (lf 7674584199774221926408) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3408225)) (node (node (lf 11208532105) (lf 7895990175650529263644) (lf 11208532105) (lf 11208532105)) (node (lf 130305886822541) (lf 963875879145553984) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980549813) (lf 107759119401016) (lf 16980549813) (lf 16980549813)) (lf 112159850332227)))) (node (node (node (node (lf 1597575) (lf 954848888547205148) (lf 1597575) (lf 1597575)) (node (lf 7315234859) (lf 864776895597117468) (lf 7315234859) (lf 7315234859)) (node (lf 1712209) (lf 9371900864724097204300) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 1071964470836527172) (lf 17114783975) (lf 17114783975))) (node (node (lf 42333143932939) (lf 1144013269854871604) (lf 42333143932939) (lf 42333143932939)) (node (lf 1098981675319574676) (lf 7822284265248361283614) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827037) (lf 1130534357884059662) (lf 1827037) (lf 1827037)) (lf 3187075)) (node (node (lf 117110136283283) (lf 1144000076923781148) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091053) (lf 8265096202707324796972) (lf 16980091053) (lf 16980091053)) (node (lf 1597603) (lf 138001997561926) (lf 1597603) (lf 1597603)) (lf 3506485)) (node (node (lf 1286289) (lf 116557896908878) (lf 1286289) (lf 1286289)) (node (lf 5973270537) (lf 7896125296833490157620) (lf 5973270537) (lf 5973270537)) (node (lf 69826438291535) (lf 1153030365653811212) (lf 69826438291535) (lf 69826438291535)) (lf 3260783))) (node (node (node (lf 11074084997) (lf 918821190502998046) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 1144000075715428380) (lf 3154468903) (lf 3154468903)) (node (lf 16309182611) (lf 9372081013107238862932) (lf 16309182611) (lf 16309182611)) (node (lf 2015476) (lf 129749620686936) (lf 2015476) (lf 2015476))) (node (node (lf 112711552966797) (lf 1008913531800387648) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220161190) (lf 9298113863140357341214) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980386013) (lf 747687708499165220) (lf 16980386013) (lf 16980386013)) (lf 3293449)) (node (node (lf 47830836371463) (lf 864785696119324716) (lf 47830836371463) (lf 47830836371463)) (node (lf 17114341567) (lf 9297969756748374245422) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 1062963871671484496) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 1466531) (lf 6420178592157042720796) (lf 1466531) (lf 1466531)) (node (lf 7181295691) (lf 7822284278442500816950) (lf 7181295691) (lf 7181295691)) (node (lf 17181819116) (lf 7305793441184017317910) (lf 17181819116) (lf 17181819116)) (lf 3391869))) (node (node (node (lf 4765048839) (lf 878307491996762156) (lf 4765048839) (lf 4765048839)) (node (lf 167130062766124) (lf 7895981169550786134046) (lf 167130062766124) (lf 167130062766124)) (node (lf 1098999269653364932) (lf 85221278810120) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445872513900345131196)) (node (node (lf 96217938911371) (lf 138546787237923) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548459) (lf 6715425585324827770924) (lf 1548459) (lf 1548459)) (node (lf 193520556769360) (lf 91269867831334) (lf 193520556769360) (lf 193520556769360)) (lf 3391773)) (node (node (lf 118209782210711) (lf 1135002773273673774) (lf 118209782210711) (lf 118209782210711)) (node (lf 1614019) (lf 918829986730311726) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 17181925464) (lf 7449976939) (lf 7449976939)) (lf 3539285)) (node (node (lf 1368103) (lf 774704903049543708) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 8265105215404137693238) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 68727329300565) (lf 9076734923155465437220) (lf 68727329300565) (lf 68727329300565)) (lf 107212988088350))) (node (node (node (lf 1122439) (lf 918841538044854318) (lf 1122439) (lf 1122439)) (node (lf 64324987412501) (lf 7527082316872943042590) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104419007622332438) (lf 85221547245580) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304359002337)) (node (node (lf 3422724115) (lf 1144037459110920259) (lf 3422724115) (lf 3422724115)) (node (lf 4362575917) (lf 7822284272944942678060) (lf 4362575917) (lf 4362575917)) (node (lf 876611) (lf 1130517868833275972) (lf 876611) (lf 876611)) (lf 3162407)) (node (node (lf 10537312397) (lf 1008906381753581622) (lf 10537312397) (lf 10537312397)) (node (lf 5839118407) (lf 9298122879135705120814) (lf 5839118407) (lf 5839118407)) (node (lf 139104127639757) (lf 882780300735184904) (lf 139104127639757) (lf 139104127639757)) (lf 3539297)) (node (node (lf 1360008) (lf 6715425576528734748700) (lf 1360008) (lf 1360008)) (node (lf 8707854109071898132620) (lf 7896161332227578953792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104664461525) (lf 6980042808) (lf 139104664461525) (lf 139104664461525)) (lf 116557896908867))))) (node (node (node (node (node (lf 548875) (lf 138548129792035) (lf 548875) (lf 548875)) (node (lf 7181017131) (lf 7896017197248293535772) (lf 7181017131) (lf 7181017131)) (node (lf 61028331806791) (lf 9298122889031309770816) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826975260759) (lf 8707755023276515573828) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1138699) (lf 1135002771931029550) (lf 1138699) (lf 1138699)) (node (lf 93089501971846011145191444) (lf 9297969747952281223198) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 999917328870719638) (lf 140746884603916) (lf 999917328870719638) (lf 999917328870719638)) (lf 17249067233)) (node (node (lf 14161436819) (lf 774704907478728732) (lf 14161436819) (lf 14161436819)) (node (lf 8389107765) (lf 918828887218683948) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 1062957274601717828) (lf 1892581) (lf 1892581)) (lf 3195179)) (node (node (lf 1288063580369010710) (lf 954868683783176256) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 126457193447558) (lf 7527091336166825705524) (lf 126457193447558) (lf 126457193447558)) (node (lf 16980484301) (lf 1153030365385375752) (lf 16980484301) (lf 16980484301)) (lf 3309923))) (node (node (node (lf 1089541) (lf 1134992876326379548) (lf 1089541) (lf 1089541)) (node (lf 7315234853) (lf 9371810766343270563868) (lf 7315234853) (lf 7315234853)) (node (lf 15101206733) (lf 963886874261880910) (lf 15101206733) (lf 15101206733)) (node (lf 16577650871) (lf 108858631192646) (lf 16577650871) (lf 16577650871))) (node (node (lf 95117487743115) (lf 1135007169977540662) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339772796951) (lf 918821190637289502) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827027) (lf 137998642118676) (lf 1827027) (lf 1827027)) (lf 3285391)) (node (node (lf 14295408773) (lf 864777999537930270) (lf 14295408773) (lf 14295408773)) (node (lf 4362592303) (lf 9371909854331165917228) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 1071965573368102982) (lf 7047258149) (lf 7047258149)) (lf 3211577)) (node (node (lf 1581201) (lf 963886878154211412) (lf 1581201) (lf 1581201)) (node (lf 5973254153) (lf 963869282075787316) (lf 5973254153) (lf 5973254153)) (node (lf 17114718439) (lf 78072305614862) (lf 17114718439) (lf 17114718439)) (lf 3195253))) (node (node (node (lf 11074183301) (lf 954870333990141982) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810447) (lf 9371909845535072895004) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327403610181) (lf 698136016694919176) (lf 64327403610181) (lf 64327403610181)) (lf 2072827)) (node (node (lf 7527046286980976582788) (lf 112163272900684) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 35737953558581) (lf 9371954882630858309662) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832738461) (lf 137999715860516) (lf 14832738461) (lf 14832738461)) (lf 3244303)) (node (node (lf 12282159251) (lf 1008900884195442732) (lf 12282159251) (lf 12282159251)) (node (lf 17114325167) (lf 7896026214343152943150) (lf 17114325167) (lf 17114325167)) (node (lf 7449927751) (lf 140751448268880) (lf 7449927751) (lf 7449927751)) (lf 3391821)) (node (node (lf 10773348923200854310916) (lf 711654508266242076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772246155) (lf 7822338321638029361206) (lf 15772246155) (lf 15772246155)) (node (lf 7986913395) (lf 140747555405846) (lf 7986913395) (lf 7986913395)) (lf 3359103))) (node (node (node (lf 10134610055) (lf 954857684640038947) (lf 10134610055) (lf 10134610055)) (node (lf 7717953587) (lf 6715398556030482104350) (lf 7717953587) (lf 7717953587)) (node (lf 1098999269653250196) (lf 140747891343368) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1720444884832141422)) (node (node (lf 783713206245908618) (lf 1008922871206674499) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564827) (lf 8264952087519248678956) (lf 1564827) (lf 1564827)) (node (lf 141302345490641) (lf 140754334040102) (lf 141302345490641) (lf 141302345490641)) (lf 3359007)) (node (node (lf 10067542152) (lf 98965710815284) (lf 10067542152) (lf 10067542152)) (node (lf 5704884293) (lf 9371864819434403758126) (lf 5704884293) (lf 5704884293)) (node (lf 9224444023324234301610) (lf 138005219033192) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835)) (node (node (lf 11745419399) (lf 9371720694350722990108) (lf 11745419399) (lf 11745419399)) (node (lf 112713566560397) (lf 918839882334961728) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980549875) (lf 882796793409601574) (lf 16980549875) (lf 16980549875)) (lf 95667175841838)))) (node (node (node (node (lf 1106053) (lf 711654505380560924) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 7527091322972686172188) (lf 15772000427) (lf 15772000427)) (node (lf 61028197556239) (lf 9372081002112122585152) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826975031351) (lf 936856481612562500) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5033517067) (lf 107214463942708) (lf 5033517067) (lf 5033517067)) (node (lf 99517816152213) (lf 7822239229252087496734) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 891797947900542990) (lf 53332287348821) (lf 53332287348821)) (lf 17249050849)) (node (node (lf 46731190509573) (lf 864776900026302492) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953559221) (lf 9298077842039919706156) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 1130537660042870852) (lf 1876131) (lf 1876131)) (lf 3309873)) (node (node (lf 14966579351) (lf 1144019868133081152) (lf 14966579351) (lf 14966579351)) (node (lf 5973270597) (lf 7527136372163099492404) (lf 5973270597) (lf 5973270597)) (node (lf 139104127590573) (lf 140746615881736) (lf 139104127590573) (lf 139104127590573)) (lf 3178861))) (node (node (node (lf 2483134469) (lf 878296495940796446) (lf 2483134469) (lf 2483134469)) (node (lf 846771849111306380) (lf 8265060165114212745244) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 1135024762163740750) (lf 1728595) (lf 1728595)) (node (lf 140204310323383) (lf 1062958370959196230) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 112711552835723) (lf 105558351306816) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508503) (lf 9371864810638310735902) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 140747421474836) (lf 1728715) (lf 1728715)) (lf 3449251)) (node (node (lf 117110136348821) (lf 963857191340261406) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309023) (lf 6715425586424339398702) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 140750777180230) (lf 6778560549) (lf 6778560549)) (lf 3522875)) (node (node (lf 303139) (lf 1008923973939626070) (lf 303139) (lf 303139)) (node (lf 7047094281) (lf 9298113875234985246772) (lf 7047094281) (lf 7047094281)) (node (lf 140203773452463) (lf 7305793440084505690132) (lf 140203773452463) (lf 140203773452463)) (lf 3277175))) (node (node (node (lf 1006706695) (lf 1134993975838007326) (lf 1006706695) (lf 1006706695)) (node (lf 855780147877691534) (lf 6420241643651337650206) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308436063486623812) (lf 1130511267736879112) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2072701)) (node (node (lf 25840603750407) (lf 1008918479804039244) (lf 25840603750407) (lf 25840603750407)) (node (lf 1007677) (lf 7084333445201925619756) (lf 1007677) (lf 1007677)) (node (lf 17114603743) (lf 1071946881670430756) (lf 17114603743) (lf 17114603743)) (lf 3293461)) (node (node (lf 14429708439) (lf 819750799357165614) (lf 14429708439) (lf 14429708439)) (node (lf 1441187619047702584) (lf 7527136368864564609070) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 138004547862616) (lf 16577847527) (lf 16577847527)) (lf 3408207)) (node (node (lf 15369347237) (lf 9297870667660967264284) (lf 15369347237) (lf 15369347237)) (node (lf 59928820162635) (lf 954863182198456374) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443662515) (lf 882795692824231972) (lf 16443662515) (lf 16443662515)) (lf 3506559))) (node (node (node (lf 13355901063) (lf 1008913530458210348) (lf 13355901063) (lf 13355901063)) (node (lf 16308936883) (lf 7822203200455068467230) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254343) (lf 747682759690207244) (lf 65426915254343) (lf 65426915254343)) (lf 9445881521099734106334)) (node (node (lf 114908697059465) (lf 1144030862041055299) (lf 114908697059465) (lf 114908697059465)) (node (lf 2056371) (lf 819749695416352812) (lf 2056371) (lf 2056371)) (node (lf 15101305041) (lf 16845176888) (lf 15101305041) (lf 15101305041)) (lf 3490079)) (node (node (lf 1302683) (lf 1135006071808557108) (lf 1302683) (lf 1302683)) (node (lf 117111747289221) (lf 1135002771931119662) (lf 117111747289221) (lf 117111747289221)) (node (lf 68726792429645) (lf 1130537662861443182) (lf 68726792429645) (lf 68726792429645)) (lf 3539291)) (node (node (lf 100617059360903) (lf 7527055294175667142684) (lf 100617059360903) (lf 100617059360903)) (node (lf 130306155323533) (lf 9298077853035035983936) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104664576181) (lf 140748629147686) (lf 139104664576181) (lf 139104664576181)) (lf 107214464483380)))) (node (node (node (node (lf 1138823) (lf 878297595318222876) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 9297978754052024352796) (lf 1417261) (lf 1417261)) (node (lf 12322920481182758551566) (lf 7896161338824648720460) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114783987) (lf 1071964470836396100) (lf 17114783987) (lf 17114783987))) (node (node (lf 7453250302387237781643) (lf 1008905279020490804) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 9371765731446508404766) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 137998239596558) (lf 680011) (lf 680011)) (lf 2105569)) (node (node (lf 12147925139) (lf 963856091828633628) (lf 12147925139) (lf 12147925139)) (node (lf 12685058205) (lf 1135001672419491884) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 936857584546742342) (lf 1925315) (lf 1925315)) (lf 3391797)) (node (node (lf 1302673) (lf 1008918476381487180) (lf 1302673) (lf 1302673)) (node (lf 7047094343) (lf 9298023803242437673012) (lf 7047094343) (lf 7047094343)) (node (lf 1957999) (lf 882782499758440460) (lf 1957999) (lf 1957999)) (lf 3162479))) (node (node (node (lf 4630814725) (lf 878300893987373086) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 963856087936253980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 9298122900026426048596) (lf 14295916691) (lf 14295916691)) (node (lf 17181884660) (lf 1153052359779008582) (lf 17181884660) (lf 17181884660))) (node (node (lf 95118293049477) (lf 954870336271843392) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730989123407855638) (lf 1134993975838097438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 137998776467478) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178761)) (node (node (lf 30238650327059) (lf 783720902826508332) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523341855) (lf 7822230230848925761582) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 138002668650576) (lf 16443547845) (lf 16443547845)) (lf 3440961)) (node (node (lf 1351843) (lf 1144037460319125600) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 9372080995515052818484) (lf 5302231115) (lf 5302231115)) (node (lf 17248936145) (lf 891794097059708948) (lf 17248936145) (lf 17248936145)) (lf 3187075))) (node (node (node (lf 1543626759) (lf 810742494416699427) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664227982) (lf 7527046288075924013086) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 85221278679048) (lf 117112149942421) (lf 117112149942421)) (lf 1711436586065690684)) (node (node (lf 9961593105863866925062) (lf 117653516173379) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 94905178124558540946620442) (lf 8264925065921484406828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587295) (lf 1130512369261789222) (lf 17114587295) (lf 17114587295)) (lf 3293463)) (node (node (lf 100615985488019) (lf 954858788178526254) (lf 100615985488019) (lf 100615985488019)) (node (lf 581699) (lf 8265006131814288850990) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 138005219033176) (lf 16577781927) (lf 16577781927)) (lf 3391829)) (node (node (lf 99517413499013) (lf 6715389547731715719196) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388872717) (lf 7896161326730020814902) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056519836713138) (lf 891802893152731172) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13086867491))) (node (node (node (lf 145136138895364) (lf 864786790262095907) (lf 145136138895364) (lf 145136138895364)) (node (lf 1482805) (lf 9371729702649489375262) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788998) (lf 936833944040112140) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 9408965512754617893054)) (node (node (lf 14026940553) (lf 1144031961552699459) (lf 14026940553) (lf 14026940553)) (node (lf 9224227824150015983770) (lf 9371765739143089799212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827459) (lf 891820488761327684) (lf 827459) (lf 827459)) (lf 3227941)) (node (node (lf 1279055281468424212) (lf 100065222443062) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1026937276495052932) (lf 9298113871936450363438) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16980484331) (lf 7305793433487435923464) (lf 16980484331) (lf 16980484331)) (lf 3473761)) (node (node (lf 11141415048) (lf 8264925057125391384604) (lf 11141415048) (lf 11141415048)) (node (lf 8707854109071898132676) (lf 1008911876090347584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443547861) (lf 108857557303352) (lf 16443547861) (lf 16443547861)) (lf 112163273441356)))) (node (node (node (node (lf 1204363) (lf 954870333855924252) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 7822284264148849655836) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465229) (lf 8265105227498765598796) (lf 5436465229) (lf 5436465229)) (node (lf 17114783959) (lf 140750642544708) (lf 17114783959) (lf 17114783959))) (node (node (lf 24740957888517) (lf 878307492667850806) (lf 24740957888517) (lf 24740957888517)) (node (lf 1098977826827436180) (lf 7896071241543333707806) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810643) (lf 140747891392526) (lf 1810643) (lf 1810643)) (lf 3195139)) (node (node (lf 10537312389) (lf 774706006990356510) (lf 10537312389) (lf 10537312389)) (node (lf 16980091037) (lf 9298113870836938735660) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 108862053875782) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031)) (node (node (lf 1581213) (lf 117657408553038) (lf 1581213) (lf 1581213)) (node (lf 7047012361) (lf 8265060178308352278580) (lf 7047012361) (lf 7047012361)) (node (lf 69826438094895) (lf 76972793987084) (lf 69826438094895) (lf 69826438094895)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 918841536971112478) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 7896161312436369653788) (lf 7449468971) (lf 7449468971)) (node (lf 8929188018558074372242) (lf 9298167937122211463254) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2097398) (lf 130849266532440) (lf 2097398) (lf 2097398))) (node (node (lf 6346382602072256233604) (lf 1135012667535654947) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107989974220161174) (lf 9371900839435329765406) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832804045) (lf 882795697320525860) (lf 14832804045) (lf 14832804045)) (lf 3178765)) (node (node (lf 47832447049751) (lf 918828891647868972) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292335) (lf 9371756733043346669614) (lf 12819292335) (lf 12819292335)) (node (lf 7449944167) (lf 1062963869524000848) (lf 7449944167) (lf 7449944167)) (lf 3293509)) (node (node (lf 1351717) (lf 6641539521041959993372) (lf 1351717) (lf 1351717)) (node (lf 5302214667) (lf 8265006136212335362102) (lf 5302214667) (lf 5302214667)) (node (lf 15973843152) (lf 882787997316579350) (lf 15973843152) (lf 15973843152)) (lf 3416479))) (node (node (node (lf 9597689991) (lf 918828892922937388) (lf 9597689991) (lf 9597689991)) (node (lf 20401471532) (lf 8264916051025648255006) (lf 20401471532) (lf 20401471532)) (node (lf 990909030104334484) (lf 137997836943368) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445872513900345000124)) (node (node (lf 96217938911367) (lf 138546787237955) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548443) (lf 7084360466799689891884) (lf 1548443) (lf 1548443)) (node (lf 193520556769360) (lf 137999850209318) (lf 193520556769360) (lf 193520556769360)) (lf 3440925)) (node (node (lf 7896026205551422750854) (lf 1144009972528431150) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1630403) (lf 7822338317239982850094) (lf 1630403) (lf 1630403)) (node (lf 7449960523) (lf 129752774836328) (lf 7449960523) (lf 7449960523)) (lf 3359063)) (node (node (lf 10846928735012479320070) (lf 7822194192156302082076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12248998395249496195084) (lf 9298122883533751631926) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 68727329169461) (lf 90166933520420) (lf 68727329169461) (lf 68727329169461)) (lf 94568939913260))) (node (node (node (lf 9731907717) (lf 107214061289518) (lf 9731907717) (lf 9731907717)) (node (lf 31339638464533) (lf 810734799580200990) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 137998105378828) (lf 135804116164807) (lf 135804116164807)) (lf 141304359002305)) (node (node (lf 3422740499) (lf 1144037463741677664) (lf 3422740499) (lf 3422740499)) (node (lf 4362575901) (lf 7896071249239915102252) (lf 4362575901) (lf 4362575901)) (node (lf 876579) (lf 107762542116932) (lf 876579) (lf 876579)) (lf 3211559)) (node (node (lf 8117414155484147122316) (lf 1135007171320184886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5302181895) (lf 9371909855430677545006) (lf 5302181895) (lf 5302181895)) (node (lf 130307900154029) (lf 1153029265873731592) (lf 130307900154029) (lf 130307900154029)) (lf 3162467)) (node (node (lf 1343624) (lf 7084360458003596869660) (lf 1343624) (lf 1343624)) (node (lf 8707854107422429315212) (lf 8265096213702441074752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664461493) (lf 17180590136) (lf 139104664461493) (lf 139104664461493)) (lf 116561319952468))))))
set_option maxRecDepth 524288 in
private def p28126 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf220bfc16d02fd076e0db81da86e70d741b9437986ba0de22b3c64d0acd197e323865e8cbb191c32e465b8c8e196a13ac1bd04e910fe1b1843e832705bc0c946638c8e198a6ecc30d0ca90dd61ae837486e30d741b84631868618c2063c649018d374e0388e8c9b970d7474f4dc9898a39ba6d5c3ed06e91ef617582e5057908e63de8163047105160a2802484731ef46d580630b9e374a119c23305ba08e26ddc49b05ae3ca43b64dab8f7a36ec6e4805b1ba6376c2a18dcb1bb236ac1af87bd08d211cc1618ddc9e5f019474e4f2d80ca3cae2a88e9c87e714cc1f94e63867e398a794c77b0e591c1639887049d5f134c7574dd39ba6376c1cd8dd89e17185436ccf0b0db135d622787578eea11663df875688af06040d642b988b2115a0f1c1b10a86078a0f9c06d03720ae40f947bd9aea37641d88dda8ed306c43de476189361d843da87689e4f150c77f4f0388a23c0c3ab4f2580e23a3a787c4811e1d1af603b82290d7a097c3b8870e870f016c1c34f23897e1182002c00501ad3c8677a81ac801315140044f1f8aba16823c8c7b90f211b163db86c48f371eb43cd4f1d845214ac1ed8f109e37007c0754dab870e36aa3c0c5a10e0a1cc43d047298f921ca416b40098aba18543d587b30f721cc43c086d90a0a00240a14f1981f6112401a81129dff06c477f4f178e621b62782c2ab1e09119e31382c088c7118c24f84669e2b189c245437786ba0dda769c4af0952121237eced30df91b463db86d09e270abc30a41e38556078a1f9c35d008a0fca156c1b105593c462ae857487eb1444289802487e70fd41ba43e787e60f9c25b4f0f88fe12da786c6170a3d3c2e39887b28a971ee43c08504855b152c1564f098dba1ba2783c21305ed3c160d8854d03c53c0e3df8f018eea137a77fc24103c13bf611d80ea8f1b1e3438245158a9e18cc28a85b08f7b090c0f0448d86be1ef2245c48b094e123277dc0710b9d3b2e21984889b5705946d5477f86ba1dfa3c6c7310f1a156a1c4c7710d790b0e2aa806507110b0616082e305851c0e0d78eca8dab1c04363c7ad0d8d0e0e1af8382870f06c407d82ab03c6050c381879f0da90a8e035838682630744098829f85460b6c14f4ef982d6191419b86691ca2061a77bc14f09aa122277ac12309861182779cef1172e0c2c56f4ef186020bec17e8ae88947128c24e83430ce53bbe31086ce9ddb14ec0ed445788ae12da775c091017d146e19f82ba8457146c01241c7835e00bc11581c69dd304bc14e4ee78122030a772c1b903e7155c0f94ee38fa21cbe16b873d0e5d1c8e3da87229dc302440604edf82e605b40604edd886a175a3d3c7b90f4d3b6e04880e29db306ec1068024855b0ab40f1401b8036147a76bc1b90aa6147a76ac0e90d6d1c363d6870c9da71edc38447598f6a1d623dec03f06ed1ab63de86ad1da31dd42704ecf85fe0d3a766c1af038d194e32186529d9709fc293803303913b260d8805b0556078416486fd0f6e1c92300c6010cbd3b1e0a784d50325031e26b83490ce903160628011018d18c632484d30c6219ca762c16b0666034c0c44ec38bfa17b428f4ec1861615cc32b468b8ef21dec39c46618c920cf4267868b0ce6153c18984bd0cc2158475b4ebb899e3aea75fc49509b93af632384c10be6198a75dc6490d160cf433a447b88f61abe35786ea82ef05a4270844b02ed3ae626286609d6f191c32f86610b9a14c428f46a180920dca34fc00d0d421a7a75ac56507910e2e037838a9d67192430b8673094e175a758c4e30cd6120e3e3877287170d7c241855507153abe1a386769d5b149c0e346cf868619c2355c6ab0d9d3aae26d81ac9d5309cc17b4ea7897e0ff2752c5fb0c793a8e13582bc8cef192433b4c9d86ba06dc02580248d971ee436547978f6e1e5a64dcc9d193612da750c6f50f113a7e29d804b06e91cfe3b8873e8deb1ee437a409782e6025a1c2c35f07093a761af83869d2f156412845cf86be3a5a148c2910a72173c3014e93839a0092373ce930dcd3a6e2cb82549cb71054376c6b10dd9194632186508ea3396c3a84e998c9207cc2a985570ced3a5e2ac83869d2b06e40f94e938f921dca093c119024e0092748c35f07153a3e1af855907153a360dc855903e51b3634186850cf2302a353c6a70d991b063d686c08d9b1b34089474d8f921d32745c79f0d991e4e3d687929d13191c3304e878ee61d7e3e4875e8833165c20c4e858dba1dd2358c6b10ea13a0e3b984e29d03395c3ba46af8d5e1d8273ece7d154a067c4e84e7d833239f273fc7190f6a1b7a73ec195144d19c632486709cf705bc0b980e29cf3082c1284e778d661f0a73ac0990ad239c2162c7c70f75096616282eb04b139ce0dd81bd05ed39c610582349cdf191c18e85930cc5195632186549cdb39741a74e6b8e6a1b763df86dc9cd3072c18a822e8e2f1efc38b4e6786c20d8c25b4e65821617642304e6384d63986105831505ed397e0b481769cbb395c39a477f8a6e0dda39dc6f301d31edc37e40e781ce005c07446b58d6a1cea34ec69d0efe141272dc7a30f99396621984609caf1efc3de4e558e66394e3e486e69ca31f3c377c77b0ddd1f1e3e487c69c9f026411a4e4d862a08c2371c7c70f921cca359c6b30dc5392e0b482ff02ed39260b58329030d391e2b382f1096d) (q (ReplayFast.packedGroup 6 0x40a47fe88550b6e034c64f502981de39ea77ec2df05e208d480f817102e632046709025004a06dc2898ccd1d3a348c77e86ff0dea3d546af4efd82e605bc2a6805d1dfe078477e8c98a04f03bc070501f82e205cc0dc8025203e40966af835f1a460d74811c3911a0d407e25284b506ba0ffc1af901d044e218480f8c7318ea40861c88c7ca03f0d741ed83d919f60d742db8d10a03b0d7c1ae901d045221841ed8cbf19ee07d4626839f1a05407663a8c6d03ea311480dc39f18f940666418c8105be0bc411a817105ce05cc6378251048621541138c6d036e32740128c7306be0e4463a485582e205cc42a88530049405e1138c6ca02b05cc0b88c9d18e600f41d48c448c03130418c8600a027079c0f48e90a023028c0bc500f83ca07f2806c12902cd402e0b3804703fd160e2bc85830a3d4026299853108b9401e73686569f771a347dd500589aa189c0ae8488a0071a3418f84c91fca3a242f385fe8e6f1c8c39b50018c9a3ffe2b284b69ffb06ec0dc824e9ff719140b487129ff30a5c7ee4ff7842209522ffc5810aee147a2f7c5ef0bfe147a7face8509c13fce74284e29fe314dc3dc83771fdf02e40bf4fed895e12a42444feb83123fa637384e09fcf07941294fe5863e197a7f1c4c91f753f8604281fe9fbf048414f4f8d85ba0b640f38f8c9fbb14e40ed4fdb8c3e18fa12bc61f09a619ca129c25705ca094a7eccf770e793f5e218872c9fab07941604fd38d0e3f262d58fc89fa3048c22f4fcf83ca3f363de82509f971ad424d4fc9868e19d238fc71f0e293f1e1898e889f8b0cdc3354f7f82163dfa7e1c219050d040e2e981029d37032474d4fc18c4219ca7dfc5390a6a198a7dec5730ca53eee18f8e8885ab0b5410c82889f731a047dbc5ab1ddd1a3e3478fb58bea197a7d9c1ef0a353ec62c2857b0a3d3ebe19586689f5b0c1c2ef86549f57072c13682989f170c747c54fa986f61212053c0b1014d3e9e0e58298814f029c0124fa584d60a727d1c4a907f90f361e6844e9f431cac3e14f9f8c0a04d41604f9d88c212bc1fe47318e620f727cdc3b707b93e6609484609f2f1c8c3754f8b897a3e2a7cac53706e93e4e2d5834704a201a412a4f918f8e19aa7c7c43702113e3606d824e8ebb1b943ae4f8b8d263de27c4c30d1f0f15a432b4f8582420a727c1c1cb05353e0621984869eff176414e4f7d80d200927bdc07d03fd3de62c48e889eef1f0c3ad84dc9eeb162c05a82349ee71bb420b4ee38c8a183c1318ee28f9b0cdc3348e51031115562aa83828ea7034c322859f082e1d3c3a986b10e261bc43e6818b08ea19b27b8c0990ad208d27b7c59f0cd51d463358751082d3db617582309ed71cac3e74ee39dc619b27b4c33b04a93d9e30786689ecb0c0c051817b822205ea7b1c5551e5d1cc639887c29ec311847afc45d0f0701243c14f5d826a181415f4f5b83ca093a79fc52f1e7d013e02780769eb31d5422a4103820609d2793c0691e4d3c6e0338f1b02bd3d5e0358f2a9e9f14ec7a74f558a4e3cfa7a9c53b00960de27a8c70d04bd3d3e02583768f7301243dc4f4d808a1dba7a5c7490e851da62a487688d6f1adc03b4f49871201da7a3c12905393d161e185669e8709ac15f4f418d7e029279fc02f044a3b3279ec03504fe072279dc26b067e0afa79cc49d09113cde2838e9c9e6b0c547384f3382920422798c03506aa03ec3bd8f1888031c8415b43fb87f612842004f298b1616fa793c24d0aa7154c74a443d8c6610f42e98108828303ec0a04f058bce147a776c77309c13b7627087130ee93b1e13582989d8309cc7464ebb8426147a75cc2450b41078e02d81e29d5b1cb436d4e998972117a723c11d02111a8e35180d68dab090436a46c788e20e1a351c6c70d4536ae25f87c988be12bc1fc47bf8a9a0e1a3dcc45b0efd1ede03283848f6b135c0c947af82fe06b23d6c3c5012d1e8e6608cc3096d096619f82588f3f01647934787843609e438347858c82173431f47838a660dd236ac0d70daa07823bdce8b00191de60dc8e988ee31934723476f86ba36aa3b6c05d1e091dae0d78eac8e7b190c76046018c8e1802330c6611d7506260b58188838b06bc0e241c9835e07220bcc16902f105ee0b4817a86d70d541b5418b82d6062a0c3c16b030d06160b5818483bf06c40ef41e183620782336c6450cd919a632286688ccf191433346578c86195a335c6450cd51bc639e86f08dcb1cf4372472b8ef61caa3adc77b0ef11d2e3bd875a8e631dec3a546c98e621b22388c7710e211aa63b886a88daf1dc436b46c38ee21b0a3a4c7a30e911c663da87188e271efc38947078f7e1c1a3a3c7bf0e8d1cb63e4872c8e3f1f2438f46a58f3e1a923b3c79f0f5d0f063d683c084d31ee413442098f72082234dc7b70d3514163c385048ecb1e1428247458f06141224dc76f09351d0e3b5849a8e5b1d9424d472b8eda126a389c76709350f063a183c08e231d141e042d78e5a0b5a383c72b05ad09a638882688d4b1c4c13442098e0e0822006c6a500191a8e351800c8d371a6c00646a98d52003275ac55107050b0e1af82c285470d7c1514e9f836e3bb2746c64b1db9071e29681c69cdf05bc7634ddd86c23ad26edc6471d711a861ae86a0821305c408445d78c96175a337c6490cdd19ce32486728ceb192433a43c986c2) (ReplayFast.packedGroup 6 0x1f940db803d00491f963f28cd918ee0f5417882df05ce08bc11c822501da093c64882410102215236accd907aa1f946228c77004e153402e817302de03ac64880890daa10446a085b38b66351a622c2f105ce03b412747e59cf6336463b83d505e205c416f82e702e6093c64882410fd21f94012803d045e08e411289368f47089466843db8bce175a1eac7a302e205cc1ea8c9d07b50f561ea8c5d1057340c1d38d488f470f5468f83d518ba1cee1ce8d488d771cec0f0450f808e3fe21eac02707aa16d428743d587aa143e2878c550756315a287c3b1075e34d21eac50f07aa0ec41cf8c790e1e35441fa8cc5192608947aa86bb19351c3e25a84ad094a12cc3d18d270a4e3d5429f870d8dea1e242ad43d587aa009a287c0270a1e0f5235ec0a3126d143e0b98171193a009c1d485b91a210fd617882e702e605bc0758e9705450f6e2e781fa87ab16e4633422b8ac23b5a0e3c1d7045d03c60b881730a3208aa070c3eb06e900ee0b8817307e9009e1ea80270076341c03bcd5f074a353201dc03f18c200ec6a6405180a201da01dc3b11abd009e1ea82df05e208d407080270a1e12cc252803f0076117c25a83ff007a03c411486bd07b62c240e38ca5071e3cac65041c782da276c16f82ed038d1af601f8cff1e5633dc1cd8d028a1f03840138c571e5631441c4c39b18b90dae04480a4838f044414c8ae081e3311401f805598e631f41d28c78804f038401380551e5631d202ad01b004f03841ea80f100aa009c1cf83931a06012c66481c71e921bea078c0271e5608a468f80f10d721c2c12f823b193e013c64740f1896a05c425684a5096605cc37a81c70f4632741d48cf681c30bc4070823b07aa0b7c11a80f1004e0dac2878c45007e00f46398efd18da14ac1c446bb8dea1c2a287c22904be1c2c3c886f51e3a071c287804b007e312a287cc4d007a32fa1b5c4b5094a320c6318229007e0ffc68583db105503c617882e701c2094412a823b07aa009c1b58efd01e214b41c4cecd1ea21bda1b5c2f105ce0384128825507aa05cc0b88c9d0476009c1b586bd18e60e4c287436b82e605c464e80550a1e0e241b58d268a1f0dac63a43898452097c38587911e3a33dc1b5c559054503c601384b5095a12942598efd188e097c387838900ee015464540e187aa0dac77e850f195a038462580f1189232f2078c36b195a038462583d50a1e3bf40b9816f188e3a5465886bb0e1a326c0784cb1804e12d425684a5096601dc02a80510f4632c40aa8e8e99170a8c3d14c478ab233041cf8cc881e303ac64440e18a5a333c65683d506d6143c2ae8efd02e605bc0e386f70f261c342ba8c9b07b203c462a80e1188d03c666783d506d6143c2ae8efd0a5a071c37b87930aea0f643868c9b0df6097c12180f1071205cc0b780eb07aa009c03b80550b9e323a078c17302de322c66c80e181e20382667ccad188a31f41d88c78995b020c1ea4ca982e605bc8134c9b848a097a415c07f127d143e6678c83004e071c37d83890a1e00fc63184b5095a1294259817302de013c0758c9a8a1f342c287808318c5143e1d48d6286d70f5416f82f1046a12d40b8816d094a12cc0b98c9d008e0ffc1b58d0b190632b41ed822913b60744570811108be2c221b5c4a5096a05cc0b88c9d07fe0f5416f82f1046a011c01e817302e2327401381d10a1e0dac4158c4c9893090c2a4805304be1bf40f0482b82e605c464e8d030e7f0ec467f436b845205b41ed852b1e3a276c57087950e7e0dac0888c49075232a2287d01518f90f5616f82f1046a12d40b884a502e6143c1ea81b7037e327401283ff10563ff4114901d203231f27fec35f094a12d41ff82f102da0b9c6408d6b1a0e348c7fe825119c2090c43e80a3102d3ff60fa839318c120ae16f82f1046a0f540b98171036e009425284b5193a0ffc28782e710be20ac6408d6b1a0e0f5c3f18d3d1ffa215407882549ffb09140788c9890570b7c1788235094a12d40b9817107aa32741ff81b7004a06fc28782e7203a09447fe43d58a1e0b7c178823502e20b9c0b9882b1dfa217c80b825504a206e4012835d204a0f5407887e2a02f3bf40b8817310aa3ff46b5824319c206e481280249ffb21540b9816f01d605c40b98ce3037200941ae8ffc9dfb3bf480b8c809057143c16f82f1046a12d40b882e7094a05cc1ff835d004a06e41288c9f19c6215477e882b19013bf611282291999338e77e82450482338a77ec4b5095a12942598c8b0486326a64fc17302de03aa444ccd304823232415cc6f18d631b4120822710a9143e77e82df05e208d480f817102e6143c113822918da06dc64e802518e60d7c63a882b071a31da415c22906be31d40b98171044e31b464e8c73094a12d41ff8c6f05e20b9c444824f18d620ac120857310f922268148393188920ae63782f105be0b9c252824f18d609042db8e891111143e16f82f1046a407c77e850f094a12d41ff882b1cf6217c07883d490c30ca41a7485f82e205cc42f886100490f5664f83d907aa31ca64fcc7707b633ea431c0ed1cf520ae178817105ce05cc0b7824f10aa3ff401288631056327c42f4ffd82de2194430882f193f034c64683db18d5143e16f82f1046a05cc0b8835d004a143c80f84b5094a0dd41fe817302e20d74012816f1056218c64e82e703f6))) (q (q (ReplayFast.packedGroup 6 0x1972238c2eb05b6072c11843f184a209540488f7c87db0c540e58f6d1f050fae17282d90b1608d21f2c61f0c7509262c98dda845b0d1c2d5867083bf187478641838692135c06386730b4e3c32079c3490f6903ae021822d03b503a61f283f1096d01ee298822a80c3112c1428112809f17cc32f402b80ce03aa013c02b009e009c62a8c5707563172018c3a51899009e027802b18ae009c0188061189a0e9462e404d809a346c68b83a119ed01360268cff072a33ea026c38f071a34d2015c04d005601f4017402b805601ea06ac163091101ee03d8026818300dc2978ecc80f705b40b980bf0b16030200dc01d003501de2978f3c809f009c02783f30712013c01383f3105501862998f4c809f0184013807b00ee347c1d78d170752013c67b407b80c2009c03b8d1f18ea0ebc68b85b50e1d01de1cf873a80c300bc038807503f9013e1f58dca800b00140a1404d81e601e4017402b801e00e40174029830636ea013c02700523264035805f009d00a6013802919720184037804e805301dc6838027001e03a469e804d00f631840158029199a320429d876e80f7009c03d8248809b009c03e8c6101d234f403b8d0708e20fb4640808903be3384013804d01a911c60ef8ce100ee341c013804d001e03a469e807b18c211c4640808901ab090406a44718ede14ec0fd4249804e01940ef8d23026a338425682e705da12cc6a6848719e20aec23882ab12f5035606a86b683bf009c0388063009f348c630839d1a9900ee12082ab009e3b540ef4027804e03a469e80f51abe03a469e83ed1a0e00ec01c83a918c100ee6af80e91a7a12d46918f2b1ad614fc1af83ed1a0e14940b8816d02e600ec05f86bb004a0a8c10b8ce1036e32646668059049200dc2e743ed808a0fb476f44b59abe03a469e81b107da408a0d8c2f105be05b40b980c1018a010c11840e9883a03a40d88c810a260bc416f823101e612d235dc17102e606e403880248b9f1aec76644b5896a05b42528173018a02fc02283f68a2703a428980651a460e546a645138362320402181b702e205cc64e802506be341c1c68d22836306c4074c0e918c106c60d88c990132017c01341b1813203a463081b10812348c0328026836306c467080c9083a12d4252809907fa0bc416f816d05ce08d4127824113e22d740518ad0836303a4630809900c6009a074c3ad1a9903560d886c501d207840ef80d509f604dc34d440780d203aa1fac30d0cad0f5672a834e87130ea439f40f180f203e202ac77b022500c6017803118a201c40fe40318712315a017c02707aa00bc07082df05e200c411781cd0076073c0db80f1080e15fc28f835f010100c601383d5005e05c40b98031036e00f4012835f01c20202018c02707aa00bc070817102e600c428980f70fbe1f8c633403180aa00c420385cf07963cfc11286f70d820dac1fa45cf998a0e9466443f587aa00bc01380e12052324c646802707aa00bc07083a50102325479583f480ab009c1ea802f01c201522d9c4890f6d101e1ea8083080d02062d9808107220e9468d45b399ee340c1cd8cfe8103020468f44078b6605cc0b88407004a009c1ea802f0b9e16d42dc86d503ea1e8c07b87e28dab0bc40b682e704a232a4671881710aa028c43e45cf82e605c4203802506be009c1ea802f01c20bc416f82e7042e08bc0fa86fd0b9e33dc66985b504a2342c65482430daa323237ec5b506be347c66e82f105ce09446b18ca90486325436ac41110fd173e1af82f105ce16d41288ca9072233546478d270f3e1bf464d45b382e605c4203802506be009c1ea802f18ea03848108c72880f009c1ea802f05e20b7c0b682e7036e06e411785b50b7209446548ce310aa204c43d80a319090386299803f01c102061c78d48805f00bc04085b3004d00be1ea802f0372318c0b88173080e0d7c6334407880e340c1c68d1e880f0e5c1d18cf681030f5401781b918c607d43fb808118fa0e8c639408187aa00bc0dc8c6303ea1fdc16f82f1045e12d425283f90b9e101c04083a30a25020625a83d5005e12940dc8c6307f20b7c17881f5045e1fdc2e780270daa02043f28940880f347c6648d631a06101c11283d7160d1fde63b8cfb1a8234e411c8f3f0a7e149438647e58fca0e341d18d1e8fcb33dc2038d0a8dab05c40b9802510be143428b859510ca170c210869310dd144e4318c7281db055431382be805f00bc73d802f01da0f52017cc450fee1b541ea8027188e144c3f2802f044a214c7aa86f70d8231241d18888989314cc01f837507960dac647803f1891214e64a824119b91f9665e82411911144e62382e705e2093c62282df0fee08bc3f2851310a6089474e8cc08fcb1b5462283d5096a05c4252817318c60fe43f28c6781060092631c17102e60d7401f8024988f0b9c178824f188a1b541ea8c7518de31ac1208c46989719e432f4c47988e312601d8e9c988f12d4252803f07f202044a9841f12a9311636a8397072a3522431c225197d1fde36a83d5096a0bc40b882e7094a05cc0db8c9d007a0fe401287e50fee093c4318c45188e0e5c66e4c4784820e346464c4590fa21fc1eb84091919218e6378c6b0812090443f47f790c60f523f2c35f07aa31d467b83d70fee03b41af8cd505e20b9c1278c8f048221f236ac3d502e205cc36a8d1706be) (ReplayFast.packedGroup 6 0x417601e8166850b0a146ec505b8bee190282cc3050222397a82bc6dd0e6a4156192834ea0a70c3436e8e5720a5354619b8d50990b0cbc6425053989239d432b50518e52080411a504f8c0a3eba826c6dd1cbd412e36e8e571cbe3e5e1418dd8856f04fc15b8f97030d412619d83509cff39fc14550478bee147a7cec30d1f3a3122020c04300820a62810c67b1abd16be81087328b5b16b42d750458bea19023cfc3310f3e1b6a821c337030d410619b879ea07f0cdc0c44465897e0ffc2578464a07b102c335503b842202b43d642218442194a81cc5970192094a81bce950cd506ee0dd81b904a140d612a825100d23b6a7f7c1e904a5199e2cb866698eb09ac2fc85eb18e93c1e3268f0682b71f1c7f78645065e05ac72987c703120ac40648729040209520abc15b02ae0092819c26b09690ac619887f70562061a658c64b196140c60208043053d312e18c85f5189540be2fa867915a104ae263831702553d461a08f50919b2334467802499ab17ec66a412f8bf6130c0974e61866e394c3e38e609f830d0c7e0502d853214e414e502b8e8e11641ef8497089d04be0978e58a0531bbc16b502784461c1a812c7cf0cd9408e26285870cc540863e387f68ef304943bc501f8c420afa72ece5d1bb1407626a815d0325406e35987ce9efb0cf47be4f9d8dca3e7280cc5a70ce13bf62d18efca02f0a9c3945015893a117a808c1cb1fbd401e0558f7b00493ff6735834e88f710c423d478b8f261e2a7d9c05f00c6093a7adc1511f65075e18a81d71eb53fe619d8ff18d2a0d4201cc31503ae00e2747c605026a3a3a7f7c5971f893f961868e5e90df10e430c85eb10dd3f460d68d39862a34e273dc3371cf63f127dec167052e18f27b6c3371ed93eee13582ba9a930c346a44f9d8f8a194a7ccc7bb0f8e313221fc43f096d3e1e19b8c4d027e39ea147c28f05ed3e162ec863c9f07042c0b34d3d861a34f201cc039045d3db6105824f1cf203242cb8f6d03113dfe19d8f7d8d120d427b8c1ff03f2018c772455380c6154a7b6ce511f893d9e31086ba9ebb112c32a4c6d8b0a31b27adc0b7045d3d46313815d057d32762618c9c9e9b0f6432b4eff84d60764731864b1dfd135e25f8f9c80db135c1a4806c9e930c0432a4f3f8bea3cf63468ad09e3f1a343204f0d8b2e3ca277fc26b1cc60cfc3268c749dfb15e47a24ee98bf604a414f4ee18a9e18ca76fc1cb04653aee3468eba9dab19e431084a30cbd3aee2c484b29d6317e40e9829e9d5f162c1194183818e168c0c14e9f832a2b1274dce671d6d1de60e8829e80db1de40368c9e896b079425a4e978b0e376a74acc950fa13a3e3fb8e7b9ca2061a730c7f71eba061a72ac49f095e0ffa6ddc18d02cd35ae1a28e6e9ac7058c07981ac837b06f46624d5f8b56031a68fc32b1a3d35467e28e9b0311353672b8f869a93195c73b8c489a8f02642b48f349a8312747d14d3d9cae1b7418a87e51892195c1758f709a7304843174d278c9a083c17b41d9862a07642fc829a9a47165c2df4d1f8f761f140a5c79f192905160a581448c5f02f43174d1b8bf2190268bc6811ddd342e0e581f89a0f1764681c4331de933fe199818899ef05c41368e6099c70c346718e5e99e317e431e4ccf81be333a095c12b1fdd338e73b8dd899c303240794cdd83ae3b8208dc11b0256009266cc49d02fd335618b8ee899a704d40b3477983e61de403480f280db3c9c3bc806d0325334617582dd05e232fa667c0dd004921be13785d690d721ac437851e999b09bc2f58eb29993187c7574cc584da0092660c3151cc239cc137851e8c5f131c0bf462b8c5e18aa65fce731d760bda65cc327197132f634085c299730c945a4401b8036147c01080e4996309bc17b42a1827e062a11bc237054132b63c986f6995307641194ca58ba2147a650c1d70465327e26b83490ced3276097817e8b5f16bc28f462b8c56147a64dc20f1e8932661928e6c992b1ad41a74c939bb232460858c8f8bb2118a646c31b017a08d2645c5ab0b7932260e584710531321609f8186990704a42314c8198ce16f263bc26b029a0afa63ac51f18e607c415e423785d608da639c61b0c4a147a637c121062e05fa636c31503b231ae105823098cf16942d4851e80c3191475840538066018201dc0530075318e180900685ab0c0c16a48558bf621523d1c5370f451dee261877a98c310cc7e84c55862e3e1202cc0591dfd1a960da86a484d306d41344209836608221e0c35907811c461ac871098a30c248084c4d86623d9a259c319096531261868178988f13247dd4c4586163ef25aec4110a8e091478f40eb8a6a03aa568c4c91fc922260258e9e90ff0cdc72987c70fee061c3028135091121ee1a385af03d239e2431c34f1cd6404242fcdcb07e608ba096c12d02fd21561358ee890a71eec72987c7102f0624409c2451f891fde19b86688fcb0c3436e8e571cbe3dfc6ec451b83ca146a3f1c61b0c4a160a3efc4cf068619ca3dac4bb084e13d23d1c371098e3fc23cfce530f8e061c15786688ef704bc2fd84608edf1dbc28f864b04de39823b7c1e90b5239e239fc5ab0e771a04063447b88f6061a02ac089005a0152387c4e10dfb120c33446d5867e3d6a35dc4d7069219ca35bc3b70935173e24e84a70a2717ec7cc44b5829a0d0415d44b38bea)) (q (ReplayFast.packedGroup 6 0x5c2158427018a0ae42db8d7298f7089c7664c7998f20e441cd8d9498f3364c1d28d9885733cb42158427018a16dc6d0839b1b39005e2158427018a005c1cf9170802f10ac21380c522e615447958383002e003c2668ddd18f231fc63e8d9f074e0ae46cb4c7987520ec42668d9518f631e415cc37306ea0ae48abc53722ad45ce6cd83b11b3145c61ce8d9ea2df1a648245025866a3b142cf86ef204945b6270868b20a91a3e18c84bd0d1d45ae39a873922d31b7472b875b22cf05dc6ec43938726459c6c34e25892638ea1bdc37b1c4a382c1d08e2ca2cf382c1d38e2c8727459c6c783931c31459e1c7839d1afd0dee1bd8e19071a38ea1bdc37b072a459a3b0c76108f9459e708838f1c49459611381c4a2c7123c2704e959d2a3eba889d1131f5d45862668f80a2bf12e422e84a709e9457625f845ca2b70d9c24a8e18a2b33a1426f5157897239628aac4dd1d0237628a9c6990c81454618084e30ee61dd43e38e571f5e19548a7c6051f093d1e1358f46a22b17d488a514d8b0e451a8a5c3130d2a3a5a860c691218145261a38670a28f1a3483c514581a63dca8a1c3051cbd450619b818aa27f0cd4387510d85fe44322c7c31d0b1d0a8619782a09edf0cd47b74855862e2152178c2f1004e15a416f8234805305ac01443f183760fc2771c3311dc51d4e19b8752a017020c805513d945a123c515513b86622d027fec2ff1ff944e639e8853864e214a888d11109c135ee8838d891af60e8c6c651378616195289ac30902f13c560aa8f14a267347c39e51318e7a2762886c309221930de2498495186d2396249849511c93ff67fe81789e67045c7994e779cee1cf2897c6dd1892026418a823505d61f92896c7e518920bac7274ecf86523b3a87fd0ff124144ae5a08b5b1f0e2d52894c6450e0d449e37384e28ab3156428f512596ee123c5be51239802123c603512195da3e1c57f4045808a0dd288fc2150acd01260248372a23b441c884cd7b2212363288dc5071d21446625784a108c1445e1848e5ea22b0c643315113a1e21f3a37ec6fd09c544467c8877299bb0c541188cdd0469443e1958060a21b0c345814c9d862e3272723c4371c8d218e184886286ef01141bb510b85fe05e2883d1071c260e4c71351098722360a883c39f0752380a882cf4f07f540c6212899a9dcf40c47735103826a122a799c43b1e6544067a7829e8d43372c1b886a10a6e0a7a21fd0f3130506f674086548097252c4af825b131d01260258048836f09b4177826f087d046e18b81bd053a0a6c0db811a9fd32a6452a8c51138502ce05980249c8f09b47234f3384da3cca0c2cfe9030943fe4a78c8512b13a361718e8ca1fb40242ca50fb978232146034d899c4238e41cf8d88a1f314cc1b850f785fe0bf418089e49f7704fc11b46e78dce061a11bcfe9030d012618a8045009208da034d0ef124d019e03380691f7543d63af8476a1e7254c12d893e998b39cc66282f6a1e31d6c271405f80ce017c0b350ef923e096c49050ed865243ae27186e7031143a619282b4a1cf0ca47f550e5959e0c2c5ac4d518f8e394c105833f1aa1436e04290daa1c74164784cf09190904ce00c800f0265411e2f49046a0f3130483c4fc382d204447e19058a15f0c3436e8e571892195c04c90ae858b0b1432b50e184c63a3a86fc15103de0b0286ec12302fd436e0f681fc98c3130c63047bd83ca1ef436a50d98a6a076a84ed09d176532967338ca5096d163e2c785f10cb9435e0e8808303ed435613182b7865e0ada0bdc30502f5434e0b4816b13994346260845ca19f14c430150cd828e41ba865c5fb1e8d18be18d862e825b130c18d80b7025943262ec8e7ea18f13547655065867e4192862c31306723fc2861c2631cfd4306189804ea17f0bec1454771a0021dc285ec3010cad0ace30c82b2a10718643118fb08567188c2c1423d847a0aca747c20306061c1a646c58b1919146e0649082857b0cfc0f283370a363a3c15e4249863a092239bc263064a415439b82b4850b0a1472f50bb839e08ca85cc1cf03f139fe1828e7f20b142de04a83c8a16b007c00c80e4a167187c76550b186220d42857c569046542b62ea843b04e9418e19d831120c542ae13982bca153079419f8f6c8513098c14450a783ca0cfc73c5037865640da852c7d10cd5428e72987c71aa142862f98dc8a0eb397c6ec810b20e9427e302848aa13b0b1c5f0509b9bb24266302905ea12f416473b8fac8fa30c343e85095839a424e04181fe8f171e2c2ba47d18f961f4464ad04b192942460db81b903f1423e313863e809f13040274e7f822239fa846c69906a1422e13882bea1131eec36d83051cbe09f46ec50878b0e196a842c2230e5141fe262907ea0db07e483681fca10704d4302859704b1420606487cca0ff1634782c5f10cb5376e2628ddb0cbe15f42c68f04a0fb0ce41a8507b8be6190283cc5f30cb540761a0901ca0ef0cfc0f290770dde1f3c3fb8fc50c0a165c7e65077866e40fc0c380c9026a41c683886d4a0eb176472c50739d8a2c52838c2eb0a353d9e3408f66a0970c34825506f84e2146a7e1c6db0dbe1ca438c8fc2a0db00f47ee506b83ca1ef47ea818d0da941a60f7824ea0cf17a474650659ca61f1c73082eb1aa1418e10590530f961ba46a850618c0a18fa82fc5d90c75) (ReplayFast.packedGroup 6 0xd8421643ef81ee139a0f1c5b91c820d7401b83911c31030e1af835d19be352a01bc35f06ba380c27381e31bd2389c1d18e2103ea37542978037002a008407b83ef1eaa1dac63d8d99042e030a1f7c35f09ce0d7470181e31bd237dc0fa8dd51c4e1be474586f70f260e8c710852f006e38b42db85b902c605947158e291b8236d41138f1104fe03ec1b381128187030c1f78e2883c70d7c1ae8e0309ce389c2a185251bee058c6e0878d03c5145e6ef82271c790d4e28b83531c19145e1cb838d1c25139e1ae835f09ce13be883839d07620e9c70244e789de0d7c1ae84e70a230e3c1cd8d7c89db17cc27644f1861e3df2277c35f06ba4422276c35d06c64342275c8e511e6124447444e79aee11961d28d8486c30d841b1846488b70d741b184930922209474c881e86f70cbc893401b809a006a121c36106c6139c27684b6809b090c1af835d08b60dec026841d09e61ea41c78d2e88b7090c1af835d0a761074279845b071e34ca1bdc35f06c20d741b1878b06f6119627784e9096d090e1af836106ba0d8c355841d06f613c4275853b009a12da07ac05d04861e043b4401b86ba0d7c00d80f508ca14341d083ab1c0914361af835d1c020e94711446586ba0e541c7839b1c1d11366568f1081eb03d422683a3071a0d7c713444d81ea006c1af84479c420d4e1c88e3881eb006c1ae8e0d06be0d74701839706ba384a011c0231aee0e546bc402387420e3c6c0401b8036008c07b88048037006c7f286e50f8a37642ec86db0f8e008c1af835d07261a0434c88ff0c7a413c45e401b8036008c474810b01ea17646ec87bb1ca6059c09a8805032e069c4268e49117903d6085835d08c500be73b8c508047006c20e835d004600bc27187750dba395c7f28c491bb20fd408580990bb215a423287fe805f10b4011c42901ea006c20e801d005e0c341ae8197034e008c27187730eea1df472986dd1cae1ad47f28dd906a60a0c2238861089a22da223c35d088d0d4e36e8c491fca0c34321835d06a6111e226884686a71b740b483531d8a14340c480d1088d143619b832f0652231444f88ab111a21e43248e6318a22172223c18701f601541dfc1b3036a1c1a011c30d06a61f5c42188b121da0ca427187730eea1df472986dd0d6a39247f28c49069e015c07d904b00a9006e20e90970046125427287750dba395c1fa85690036111c21488c7111e31441df444780361fea1dfd12f10c9006e20e8023092a13943ba86dd1fca395c6ec84450bb6177408687730f8e425c0b486430e5a0edc1de83bf0036111c3f78e5707ea15a436e8c49013205d41a98449035a3cd439f90330a1a15d43e9885d10e621643c78faf0c1a1a72286c22918911126187916e888f107427287751cae0fd42b486dd18923f940168197034e08a404c8353014a1afc2248f35106e1f54223888c88930d4c41787d310ba111e34d80d121cd006e20e8023092a13943ba86dd1fca395c6ec84450ee6190c0b4872d076e006c43e84290fd1006e20e8023092a13943ba86dd1fca395c6ec84450ee6190c0b4872d076e1f1c729851d0a2e144428685191d8a3dbc223842900361f740ba880d03320d7c1ae86811ac60e4a223c42d032e20fa011c447212e107428b85110a1a008c00e80150a320084402889901ea10a446688db076e11242b485731dbe21aa224c73107e9111e20e83670892111c3ba84e5100a10a446747a99a6a13cc6ac445b88b63572355c7a909e613bc35547a986ba384467e8cfb0f151e96195834e8f1713ac2788e668df70c3436e8e571e9a3122226c6dd1cae324c7f244498dba395c7f2844d1bb1111e223844919c51aae1ae8d111a2a13a473341c9886640547c040539c4e09fc0198e3502c6370c02986ab0df6072429685b91c5d014e07d80331e32014c0898e051c66110401f877e8d830c3473683f485d33bec17445b382ca32aa29dc53b0b6634741c68d368b670e841c78d188a7733e467e83951a01001e3d287a90d3a1b0400380a4895715743c582ba848312ac77d853b0482314c69083b11a391566326864b06be156229dc2410a76317c1cd8c5a8a770e7c29d42e98c9a0bcc17486490aa23d5c12785b08a770e746a544ab848207f222dc4f31a6d0aee290855a8557352c1cf8c5a848307d4120816308b63d8c17782e9057600f4179864b095619242588d4f090e337c319853b06ea153c128876d0b66335c65a8d291a3a0aac12183ab168e34642138493169116ce1cd839719b60ae469d85b28edb33b41cd8cea8b6701743b687691975116e0b1824103ea16cc6a78cdf1aae34747a78ceb19ae32d46968473070e328c22d863c8b67058c25584b10b65355e1cd839719b633b46ab82b900ba0ab469dc5210f19337e66f83910736340266fcd1d074a33e2363c0e11ad909060b181f519be33bc65b82411a4215340b28d4b0d8e32aa120c1f519be058c69d8243048235947ab8c969a77337c6778cb71a763d5c6b2854902ca352c655838708d211cc1618d669a77337c6778cb705560bbc17482bb05e6093c6b98d651a7605946558d930a920e1c23482c29b27352c25584b11ad213cc5a4848909262d1a6b9c64d0c9235ca69dcd3b192e35942058b429ae715442d84d4f8a82150c66b4c7d9a4a038468c42b99a9e038469b4017884e10ac2db80c51b46)))) (q (q (q (ReplayFast.packedGroup 6 0x8e23b5c04f228e0b6c16c8eb30ce2169c28f46e78c4218fa1e4c7cb0f9e1b74377818900ab3f9402a8c4882371b9c26f40938ac6024c1e44015802a046a3b4c01519891d7600a904682af00540ab4145802a0512159c01505651c3600a90828e0700546ed46c7802a31d22d6c0150b59198600a90068c57005466745ff802a33022f7c015197d179600a8cd0830700540c145b3802a3bfa2c1c0150c550fc600a83f08ab300543b741df802a077a2a0c0150fc508ae00a822a80f7005403d453f802a3ec229bc01518cd14be00a8c808a4f00546394127802a049a291c0152005147e00a85fe87e700542c142e9802a17ba053c015014d0b8600a8ed88577005476142b9802a1982155c0151d6d089e00a851e804b005401241c589a6187c3374007800e17920dccacb15c6034c52840e1807e0dca048c769012216cc3ae80910ed206e42ec82410a46038466382e11df634742a0870d1a3a0e5c1558241198e0ae40e240e183721764120852307620e6c1d58efb1986089c6298d1901c234942db8d290a7e0aec3c486f522c906e60dc82e919da1db467983a50ab214dc67442e98a5e0fcc0dc852707360eac1d282e90e061b1c3b5855918fa337a3b5c5370a623422363cd430d8e343a174c3a5073606e43b585590eee14dc1748d6e8eef0ba4686476b802a19343258cdf1a5634a429b8ed68e07149c1cd82410a7e3bec66f8d2b19861ee465182bb1d421c0a293cd550a4e16ce77d8cde8a4f00541208cc70a4e06e4326864b0a6e1ee428f8ca70a7a1c34381452f83720ec41cf83a91aaa34743bb8d0087e706e462d8c6507360e946298777189d0bbe1639054844f0b841cd822685c333b41408d54844f34ac1408cea844b2b9450280a31735024612082e105de1dac84881f900c616cc3c08299002a090466582f305c20bbc2588163010a020c65b8109004a024463f822f044a24e2048c0871a9632ac1208ccb035e024464b80571e62341429783f31ac2089c49c478182ca1daa2d9c76b0482332c677827f0b650ae61208cc7044e0ae466f424d849a16c2297c24105e60b8411783f30a5d1dde29b85588ed709040ff475d8ed6339c77d8d5d0eba34ca3b5c1dd0ed309040fc475d873635a2033c015046a08c40488e928083005419f820b04d6398c67b817305e20104012806720d11cc617582dd053102ce00a80a901651c0682c8a5a8dff04847d346f9858e45b237bcf6f1ca23b12364c5f51fbd1aae3e38faf0d4f1814345c68d0c7d197613487288c1b1384345855a8187394c3e38e4901863eba301c6271fa9177687382452221156e17f87a48a9b0ce47a145498d3218fa2a3d0a31d05150e35686568a5f0bcc297453b883a138a162c2c51f8914be12082308a5b0c647da452b9fe63142292c309045205e2290c24105e60b84118451da2b2416228cc6790491145e26f850d8e921dda1a9c34706a513b6345834e89d7108427144e7876e3b721a4c34904ad12ae7298c8489071dcc272445b8b563f9a226c3131ef910461a08c7687df162462343878b0e311a1bfc31d0b1219721b4c31d1ef10d8e82c875d08a50d86091862e86bf13041aec6950b123f1a1a9c5ab04a9090e2fa8ad083c70c7c0bf41e1861e3e9207ac5f506320a72077c26b0686407a072ce6b1cbd038e2108fd881af0cac38740c3826a427a040c30f067a0d4202ec7751cae3eb202cc6050c79014e2fd8c82809b120c26e40338dca1ada00ec6030c81006e2668486802b0054029801b003900863d086c901ad006e00a80590736014c02684e706be0d741f780811a0a090c01085b90b6e386c70e854702c6006c0b28dbf1b6603ec1c38de703ea3744113852d04fe00cc76688050df21254353405986ba014c1af8df106ba014c1af8e0500b2013427385b90b6e381c70485210a7e156c3c4805d02ca1bd46f18daf03ea1c0c6e6405d86ba014c1af8e050a86139c0b1801b1b7a0e1c0b28dae80b3014c00e801480a700541c783a10a1a013400a83a5071e139c1af8163003601640b28dc31b6e014c6eb81f51bd60e1c2a485b71c6101660108014809b00541af835d009a382c1d28e34809b0d741c780378736387a00dc015092611a4273835d06c60134275816509da117c47d84c30036116a010c35d00420e3c1cd8df480430d7c1ae8df9074a37c200ec35f06ba007470283ab1c0100761cd83951c1d00561ae803706a6078c01b84e706ba005400e8e131b4e38f429580210b6e38fc2a3855d082209145ae80f506c21e646f683690dea07d463d8dde8043390400ec01503c600dc1ae83911b4a385400e835d006e0e4427380151b4a078c70a80211b9e37cc37b870302ca36c2010c54103ea379402c8701003b1e6c5ae80e31c2d005600e84e701de078c01b835d0042030c1e580e5002a15041c88e150a42038c70b805d03ea373c11384aa80bb14842a0823b1bca01743c681e081c716dc70c40158042007427380ef01ca00dc00a85470a9a38fc1268dec802b078c010801d09ce03bc06180e501c600542db8e40802b0d747098e3d0a5608ec1a283cb002a139c01b8e3f06c20dfc22681f51bda39e40f086ff032a1e447758f1d1b3d113671e852b1bbe145c22680c086c338f42ae80f50b4237b43cc81f50f22145c78840f58a8e03d2061c0c309ce03bc1ae835f0102) (ReplayFast.packedGroup 6 0xd6c1ab84771d0e138203ac1ab00ea324a3dac35b06b21914396478382d219141ad83590e261cac3e587c3213619a23a0cfc5081640fa349cead1fc90af613582bc89a3049c012836f08bd01d60d48074897717041bbc5e70a6d01d634b80750976109c41b87b5095213443498587229a41fc1bb87fe8d270d6c1ac87db192e202c404816b0c8a1cb438987bb0f96376484c87f687ef328c1d9c4730fed01d603a87f486ef0ddc1fb4075833601d426786871f9206a466287db0ff21f9c20f8cac80eb0f2c03a83b30d26329c3a0469389721a4c27a84a70be6451c8af878308c1329e1d98c970c8a05a465347418856202a1d9c19b035220244058c970656190c1ad835902d21f6c6618ca30e561c4c24d81350f9e1f0c37486e51f8a1fdc6ec903f1c96181415782450fe20a0c3f38f3b0fd9068e1b98371001e3cda03ac19b195601d40d181a90ff9068e0d081a90c8a0d6c1ac87d902d20bfc39686db0f76392c2258ca70caa202203accab197e211403a881d03461ff203ac16b0c8a0d541ad835706b20bfc39687130ffa1b6c3a087bb0dd210ac8858c51207e026443480c91f1623ac07c80751e9a0eca65fccab034233040b5869703520d6c1aa864506b21cb43aa844f0bb21b6c1e587d920b231443f68cbf0fc1331619383291065330e0b5835b06b23f2c64d4cc183521f6a656c0d3195932fe0248e189977189c41c4cb784d63d4265ac74907c132b61ab83591cb60622655c1a91015329e1ad835903523e2c3f08c971d5a3142652cf4b07bd328e0b5835b06b2126c378818699370c0443048c3a086061c19488c299330ca428084fb0f961ba439a87f7030e3c4c4304c97835206843ec4c9383521fca3b1c35b06ae04fc23c87630de23212646c3190bea3b520e7c1cf03fd320e31581929903266421089a298ff082c16d8271046239c4021802498fb0cfc0f2825105d60af2474c8e9137d31ee72987c7102531de0e58f7098eb0d641ad871298e70cfc7e74c678b3e018206fd09101bd1fbe84887ee82e342440b848c7a122231a46dd09111b51b3e84886ce8ed742443b5476fa1221dba314d0910c511e2684887888cfb424433e4041a1220102033d09100cd02ce84880b298cb4244652475da1221d720abd09102ad0516848814485674244159470da1221c32381d0910e05179684885e48b5b42442d64661a1221982315d0910c55060e84881828b6742442d94583a122160a39bd0910e6d1566848855883bf42440ef4541a122150229fd0910a7d14de84885368a5f42442974527a122149a093d091024d148e84885228a3f424428f43f3a1220fca174d09105d1029e84880a68577424415d42b9a1220ae2155d0910555089e8488226804b42440124c5f8ad2348a62dc4c5210d12b617384ad0ce9314e26687b4989f165c7c84b5d9eee3eb2568ce530f8e410c7cf87f68cc7131433148ff8b8615842e240df81be0374012815720dd00f60fe803d03f123ee07d80570d351a8e02b80890d45186e30d8273057d18de2f9868d0c6d23ce157814291d3273c7d689c882e305c405382f091cb0cac852446d88da1c4a46dc6811a2e18842d185a70eba18ea3f7c6790fde1dae2f9876a900b0cfc17582730fb91b1e17d86c68fff1a4c4024511873a1442250c67b09411e0626087fe82b313540ac46838622412233bc3470ced0066009801885e70b9417943e98d061e02049c3e90125233e2bf8c9a919b0c247e14753861a41d2330c0b70cc11cde3238e9a8ab331b42ac46c7858e1cda142c3050509179619f86c685db05ac3a94049a1f201220dbc2ed036d0bce17985e483071a040c148c789a618a433948c58be6340a45ec679009d22de2f98f3c91630c7c455c67b1d2d227e19e868504ad1e361058c8c89db13b4270467d8cfa1e3244cc0b51d5d223e1a382f6908f211c4304813902640fa23dc13f091e11ea446c6050fd121f61638263217d21e633d85891fc521ce247823690d7124c270486588620d8a42ec6c104523ff210fc1690e661cd439486dd043e44d242cc6b50ab520de2678836909b133c7e948478e66394c3e388248f6b1a5c3da4843858e20fe1808c990ca920de34387b4905f39741a74825a07e40e47e2481f869e3ff439987390132394c3ad818909c6032420e80f883c713240f145af8b5e156a406c7c70e5208fc3354805897a1ed421385871f45119e0aa84668fff17cc72c47fb89a642ca3f7c61d0c2e147c8a347e9858e4352250c577094219d424e84a91d120b742b344a185b20b9474484a10acd1b3e2c186ce8c5b18b43d047e3858e430a0e6c083039a07da33bc5ab0ced1f7e0f28ea28fbb0954115824e8faf24ac2108928804713bc0118d7a8fab14446bb41bb84aa06ec31543d587aa061a029c0531b963ba23e9c6430e25125e1ef849708a11ee63c886da879b0f343964159887605642444019803e006400a46298c5a18a411346ad8d5a3eb23abc48f0862137c3ab8452804300842d040e585fe03942ad47a98dba395c83a43dd8a1a0f723d0c4d30cdd1e6e36e8e571fca399432a47919ca63b123c6c4cf097a19cc3c486748f174514762436382220d8a252c65f093a12943398e7303bd1e262a78e890ac20aaa3c0c6210fbd1dde03583848edf15842a882268da703fc15382690da6050a3b6c3fb1112)) (q (ReplayFast.packedGroup 6 0x138c37487cb10763f1481f840b115d200e12c802906b60d647fd864502d23b7439587c30dd21f2c7d78605100604d40aa8e4919b618dc4278f851bb1200e1ad835900523fec3e58faf0c0a0b0440a8efb0916200a40ac25900520d6c1ac8ffb0eea204621184e2900700a412c835b06b219140b48edd10820fdc46b47f984b200a41ad83591ff61dd42718423032e1fe239dc02906aa0d642b485890e75200626082bb0cb51ff60d387da8fe700a40b4835b06b2191424d47f180520d641ad81690e5a1b6c3f880290c021e04445810b22851fc645a90590bae222a3f6c1a71011128e3108fc1094e1fb42518eef0b4e168c28f8f05044d1fb613983da8baf21bc25985f50a3e188c31d44a58c8e312c25983190bea127c24e85810aee12940ef82e30bae19bc2d3851e8f6b1ed482288928f6b0964247904511291d860ef867287c300a482c81110dbe1d64668436384b200a41ad88ef11ee123c3b0887107c2234c26285870a5a0d8c32d476180520d6c1bf8ebb06c717641b1889c87c300a41aa83590146314437086df0e921d641f08cd10ad20444259889c8e7721c4051873b18a11d0e2fd86408e7732d4370473791de240c83c86af8c6e16042bb86938c46186411341578422055a12cc07504b21abc425425980ea1a4c45d825911fa00a40b4835906b6191439587cf1f5e181424d86f10e5a1ccc2ad8737118640fc44182af01921ef44524737805201d434988bb04b223f4195864502d20d6c1ac872b09361f3c37888168d27069c6494517805205a41ad83590d25096603a82591176069c401447d82160b9e2ec8fa484b301d439d884b06521cdc473847d11f200a433c8259114a323444b88d920b21b6c72981871d8a145c441425984b201d423e88f90cf20b9c478873b10961cdc473802921c6225c2fa863a84b301d417388f10e76212c1ad83570c0a188412c88a48e7701d4357473780ea11f43f788f885d30bfc09f83d485cf01d423e88f90cf6187c26980750ce61e8419e83471176220c17485a305cd0ba603a847d11f2096c1bf886c85cf01d417388e70052187c2698673067a22ec31888a50f4211f447c85d90fc6225c2d382e885cf01d430f84d30ce60b9c16c87a108fa23e432484330982197c74484b70bfa17b43b78ed2895b192433a84ad05b21cdc25b85631d111ac62d184a08d5f065c401447d80ea200c0cb847c8d0b053c3fd447d80ea212c46c807508fa22ec014830d0c8605a41ad83590e5a1c4c36d87330f761ba48858fe51d8a02644418f4910c2195c14185690a4a225c79a886c8a2f0d1c03a825711e204fc7db88a488fb00a4321816900ea0d6c1ac889f0d0a23c423e884b0e261ba446c8c851d8a22947db888288fb01d444f88f10d0a031c35d85970c0a2364014864302d20d6c1ab83590e8611f4358813519c2106a23ec0290c8605a41ad835706b21d8220ac083219a01f40124029805201d4661882284b304fc64286af08f900a6014881b08460962168c6811fb5096627187730e9a329c2cb802904b2208416888290d020712168c4e30ee61d3420a80c90f8e00a41ad83590c8a3dbc396881502d635ac408425989c61dcc3a68ca70b2e105406487c70052145c1ab8469091e20743da82d102d6204439d88291ede3134334881510321814239814d04b207c40f78e9119651ed63ba877306b60d6438987b50c8620a43f78826805300a428b819d092a1ff205cc0ad01720092376c6ed198900a601488b7033a20223f0c7cf0eb613aa014c8f30a2e06740cf80290fc21fcc321816b18ea1ba41ac835b0e5a1eec7a4880b0bb2340c40088db190a1fc23f0c195198100a60ca819d00521f6c321835b06b205ac39687730fea13ac3fc4029832a067c0ce87db19be190c0b58c750dd20d641ad872d0f761ccc280800308d21fcc3fe83010652392464d90bd1f5a06243f686d3005234e410e87e099d3168c0ef4ce78016000c1ad835902d60ca43968ca30e66050c157834e99af23dc24788ee87ef0d6c1ac816b1ed60fda479c1950a2e23cc66b816b1981335e321835b06b21c4c3e58cc107ef0cdc1fb48f391e6190c1ad8359109205ac19b872d0e261dcc3e586e909c619ac66b903e99bf200424787fc99b721242478844998f22e424788b491e711a40ce819f032a190c005800306b60d643ed87f302d60cdc6518cc70602326438987b30f963c5c4798fae99330d6c1ac816b0e26326266bc40b11ad33461aa835b08a1333e34685231997188c31f4cc782d60d6c1ac8c9b0fa61cd2662c8f5113e2302443c8f50ddb187c269835706b21a047e481c50d76237c4438cc50b2e213c069841b0dda0622661c19d100533060ce87da997f187c655c6810d75329e1ab8359082520ce30f84d30cee1a0435d88328fb3169c0e2441586ae0d6420a45178a2e01d441187d9195620a465388270ffe32b633c8d5a995719143ff47d98a2e1f640cb88108a2f01d40ce8803195a0674655835506b21fd465f8cc10a2e078a660c35506b6042c0918f030ff932fe21087f8995b06741c38cab995606543ed4cab99262024653c16b06b20d6c64bc6431db9324e03a8802906f22ac42847ff86b60d640b58edc859b0d6c1ac84e10ffe1dcc16782cd0e591ffe1ad835909da0b441698edc891b019488d848c8a2f026428b83de8fcf) (ReplayFast.packedGroup 6 0xb3636d87730f7631247a684e2859700a4186864304b205a41ad83590e5a145c36d87730f76042c62484e31bb2195c04c841d0bb215a426b42af8c8600a412c816906b60d6446584931db90786342800080771ce43ad8733000200a412c816906b60d640f0803b055e19e41a484e10e5a158427142af8016096446088eb22c6221a01dc733005205a41ad83590075078639a86dd0e6600a40b4835b06b214cc001803b8c861cb2001c001032e2022000c00104b2000c01d8493109100ee01d833100022144014800b10760bfc34088330c620c9c41c834f058e096c41a882d0fb605060e58fe080770cc40008851005209640b4835b06b21ce435a875b108213ac24d883d0c86213c41b867b05b2095a001c029000209640b4835b06b2000c424803b192e213a001c0290002002c41d833104b21404001835b09f60d5c27082cd0ee61dd43af86dd08f211dc72582af02821b5c3d886128077096401d84e100520004005883b0eea1b74725810b0f0100ee000833110a219ec000884507c220d418c825909c20004005883b066221441f0883500520d541ad87750dba1164725844f0216176414e82e304ad002e00081990ff9000612c80010ffe190c0058809010a00a412c80010ffe0b3c27087750dba397c08582d319a608da003c08501f1000601d8259005205a41ad8359000e0784321830d09361cac63a86f10dca1f0c3ba81791bb2195c27180991e9a05dc2b48001083a232445a8d410d1223547e48ec51101001e003864303c3078400588f50dda00ea0f0c49304b1001e01d800b005205a41ad835909361cac37887c303c2001c2ec8dd90596321446d88a6859700a40b4835906b61cac3e181e1000e17646ec849b0de200ec00588f50596392409a87fa8597002c014816906b20d6c39587c303c2001c2ec8dd9198a00ea0f0c02902d20d641ad849b0dca002c0858517228604a444d400780520d641ad816909361bc401d800b000e0b2c17f8305061a328c460889b026a07844538c8511ea10cc2698ecb02ce01d67b18486800f00a40b4835906b6096439587c30016001c2b483f500ea23447918433092623d203ac02902d20d641ad82590e561f0c2b483f518ea1dd40058074800f00a412c835906b605a424d86e502f2026488c8c750eea138c20e872b0f8611040058ea7000e0fd4468807589d6237a003c02904b20d641ad816909361b940bc8c750eea138c00583d911a2000445481a70fe90006014816906b20d6c12c872b0f86376463a877509c6126c372817907b2397c35a85030a02000427d84f709fa0ca4003834e8077002c12c8331005205a41ad83591206190c186851709361cac63a810b0dca1f0c3ba81791bb2195c27180991e9a17640bb8569083a234c26b88ee8017002c01d843309821a3403a84d3055a402416f865f0bda0fdc3d0862d09590fde3c4876f09090b7e26982d905be19d480088c6855b134c21984c10c8e196c74485fd05b20b7c4638fff0ce901d6346833100761104005864f0e6d00ee34682590076356c3ff403b805205a403a835906b6126c37286b50de2002c234803b0fe20bfc194834f1c92442c725809907ee1cbc10d848d05590fde280800307ed123618e82010b1208d201dc1a700750fde13c86d2855b096424a886880eb002c198825900ea1254477407586ae34c423483310a02000c27d82570c3e18c41a38d711ba6184467287b30e0a0ab467a403b80160604014817500ea06b444f83311015002e12c800b07ee19cc005825907ee178c33c863b06ae34c41aa8d1305a61b2c0c0802902ea01d4000834d035a1234634856109c643b43b98e53103e3c940c3803b19c915862f1867906aa344c1ab8d31091a158231dc63b001609641fb802902d20d6c1ac849b0de21d8c724813519be1e0e04281668ec7096400583f70ce51b2e00583f70bc619e401483050f6918ee005825907ee178c33c80290c760bfc339ccc7034e337a31dc10b04b200a40b4835b06b2397c36d86dd0e5a1dd42f0c5e109c5178e1988cd704b117860b28561875a31a2299c5f3098200a433c88bd20f20b6417c8e5f0216118c2308533094e19cc33a856103bd0fde346907a8017096419887ff07ee002c22082590ffe13843b9875f0c9e0cc4280835b09f613dc1ab876308ee184c3d587a70bc217cc6a9400b805209643ff82cf09c21dd436e8e5f08b21dcc3af864f066214041ad84fb06ae18ec3b184770c261eac36587a70016416465688ee801714041aa800b00020d6c27b81130bc6113a31dc33107ef32b447b433187ee06643c1863b06b60d6412c80291ff61f2c32281691dba18143fb866919b60cc465d47838a920fda36cc6050a9118ee1fb825900520d6c1ac8ffb0eea138c20e864502d21cac3e187f30dca430431d8e5f02f2042c04c86d91bb2195c7a685d90ad244643c18ea7033220f23c1c02907ee430436c83370d321e0a36cc7ed07ed18ee1fb90c100520d6c1ac8ffb0f960b2c182830d0cd2226c30285fb0d3218ea003c2830a4a001a1fbc7f9102a0fdc40187da87ef09641ad835900523fec3e58faf0c8a05a476e82ff07ee339c36c8c989007200c1ad835900523fec3e5832b0e6a0bfc7d7864502d20d3c3f986e5221620e416382a9106a1cbc7f0821b039620b240ac25900520d6c1ac8ffb0eea))) (q (q (ReplayFast.packedGroup 6 0x18fa1abd05f0ca5096621083b7034b3b14069859f1ee5031e06389af034a0962063c1a5125e065406342b98a86317c88840c785721a3406342b986ae267c4d982b9128a245c4d880c7055e1a644ac898910221dd4246877c85730ae41abc681018d0ae64cf89b31362245c1868643018e05a40d2892f055e25641a282b9083a1a644c4832b06621f1c7d7866b0c0a165c2df85691a921b0410d87291f9e0aa44bd42b987b2245a13ec53704a9031e13e89b1018e09244ca835704fa26c406383690982269c2c4891709c61dd436e9059096625aa13ec1a5125e09f44d982b91abe256215cc2b91312031c1b184a506ae2652252c0c7057226241b1841d0937162c2e24363864e245c18684e30eea1df485786b5069e072c825896a84fb245c06382b913120d8c271827d0eea1df44ac848d8dba395c35a90531fca37642ad8315050625aa1b1c2b91312245c1b189950df61f2c8308fae84fb0cac48b830d0c8605a488784e3047e1dcc3ba87290dba395c85781cb1fca376413e896a87ef10842cf910e86c7031c2c5899f05722624211848d221d031e15c8989128a069449780c713620fdc4d9902106c50fde15c8989128a031c4d8891707ee265462886ab0db50fde15c89890656251406389b1122e3a5c2c3831912d60fdc3e3866b091b165c2de40c7834a24bc24689b3018e16ac4ac82b904b62622246c9170572262419583d9083a0cc462785c287b3138c167c7750dba395c16742b9834a066449742af866a09b62cf842300c1069613681a5057221e413682b91f16115c13681a5057219fc15742b993620ae44d781a1122e0c3413681a5109a256419981ab13120f643748e530dba395c3998c4907ea0d3c04c856920963b7c4b543d9834a21341ec8958857326c415c868103490f66762899e857309b40d2864903020ae40b6831b07b225641a3820b05ee082c1a385ab045a39e481a85d30aae14fc73843d98572067c4c4899f1d8a1ba472b8f4905ab176432042b989b609b40d28181035a0abe19e90b084db09b415789b1128a0ae44c481a50cf63f8c2c0857705aa0d8e12d895886af10844cf42d583be08b2157c26d055e069434082d486ab1cf474084ea85ab069416a8959133e0ae44c48329128a16ac17e83550cae15a42de43558f761f0c729875b0312138c064840b0812094c8098e3685ab0ae44c4825b12890ae60cf826d84da26244a281a50302096c4ac884d035909b61368917128a069415c89af229626544cf82cb98a20af674284ea84db245c4a289b104da262419481a504b625642d58643061205ac1988e530312061c06483531fce08044bd8729054e2172136c945136206944cf8689122e0cc47298ec512b208b4136832f0c4225ea136c99f1ca63b144ac818901920d4c16e8f7c834b26cc0d289590dee267a0ebc3370c8a05ac72987c705621ca20d2c9b3034a075c4b582bd128a0c0c136819f131241dc4bd82c7108e07a429142bd87de09b20ebcf3f04d906964d989b1034a2514136819f1312075c4b5830b066e19140b5907712f60b1c1318861108e1ccc39a81dd0e521c5c363914f05a9075e136819f13120c5c1858181057a25ec68f873d0242265475884c71e9205fc2ec8c5505c60bac1378537206906964d889b303ae25ac183826d034a2624854897b1a3e0b1c32a88470bb2077402c86c6834b0b2c0d241d783ae09b648b835713120bfc13689b106c625ac1aa894507b226541fb8e530f8e20940f481e512f6056c16c868d0e050fde36d9059229a269a1aac26d13621a3413689b106c625ac1ab8989122e0d544d383e189820da21aac11120b2039436d82c706a90d8e13689b106ae06041b143d998a2028c11583550db50d8e34781ac84db245c1ab898905fe0cdc1b18945041609b44b587d10cd6165c1ec905320960b642ad90a30e650f6619b86e90e6a40fc1a780c9058e095419f897a86c7245c1ab898905fe0cdc322816b0662394c3e3882503ca25ec68f82b107ea08743944357922e0d5c1ac89b086b70c4c7f8435986263fe21abc33b061a418c4a2833102b60d56832897a86631b6c3dd82cf8a4a0fd2165c33b04161e3485189950ee613ac4cf42af834226ba136c20b215239a44bd8099045611244c4422b866e3ff43cf910a83af0c6c0e58c6b0416075c7348121053e0a64171826d04de14c47b6822b07e109660cd892e83c30b6473041a5834a26ba01dc6e90f961fdc8218605026a1532014c69920f9002e33d8368800712fc059836f0f910006198802904b205a41ad835900022384001800b1206190c396877309d60b2c469400b80060004198914d228e1cec469400380020cc4477800b0006240a005c02904b205a41ad83590c86145c3968edd0f76112c6ec400380020cc44778259005205a41ad835900061a342eb889d20b204441f086db0dba1cb43ba85e1195d000e34683628003000465f8003001609640f082af0c0a0b3c01d88b506ae22e2167c25911420d5c451403b80520bfc16782af0c0a000c01d825920aa0b1c1aa835711260b7c4754357891e1f9a1aac2cf11ea225416fc67909490b3e0018029061a190c12c816906b60d6476e872d0db61dcc3dd8dd902ee124c47142af995600020f0cf670001000e0f087ef00050786014825902d20d6c1ac8643061a078416582af0e5a) (ReplayFast.packedGroup 6 0xe610583450e7639bc09280391b7501be219848500de3b2a345c32b064a2a5a342cf0d0cd514861fb891088af189c34542398bb2210a045c04909b6022c4b1890f130a108c27187750dba41644c391430216395c1828781131a0a1432a87a90bb212fc231842d1b9608e2045c04901160d240c6845705de108c2c8897688af0bec39a86dd22164164211899d0f02115a230c4231255115e72b89a3133a1ea47a684bf13210d262118912831b108c4b3408b8092136c22b804908c2022c1a4878109c61dd43be86dd0d6a4164177818d1259147624a851c8693118426d84e30eea1df435a81ad05de1b7482c818d086640144bf86852096156c4c0418d831a25e2119c2ef21e21ce2045c1691246259c27187730eea1f1c36e910b1c96022c1a489711ede14344a6408b8216026427187751cae25bc7a490bd0bb214a42b487fd011610cc79180f388c6372c119408b92de190c01687eb042e25a422285db029e3b7407983b7077a022c4b880a50f6a1afc2ce85208ffb12544b4868522a225c2230c90b120a138c3be86b505de24340c6c627203a11840c647f9953a29ec82c89c28f0310cc260831d0be61e0475e8dc91ebd1fce21984d30c3e1fec34087f30f411fd682c8b908fe712140a98f2a8fe3431c391c6230e451fb66018b9920b2289a3f3c68d04911f6e74e813302cd0d2633c8348831b063424547c98b12451a3dac32b0cd6444424a891512d21f444d547b39e9225fa3d8c42509c619fe3ba877d0d6a19fa3d5c6e91ca61ccc33f47a38f4626b23d3c90f20b2258a3d1c91d12e2425c4dc47938a520022388c2fb20b20b1c82b40f38c3e03ca057c711015e00923a2ce530acb2544762898487bb1924105888e823f0c6c01280b7023e05fa024c2d1009103ce2458c9f1eae03ca05ec565216d01ce0e58e4c80930fbc0244065876e0f72024c073009201944cd8425017a25c44dc89ad02b712545ae4065809201cc0ad8195017a01944d58999126625bc17d86eb0ee6052c63d897f0d5b41944ae406580ca164678a84619df6119a032c74500ca1e8c3d38301029605f621284e282970cac3b9814b0ef90196180832b09c213b403289790d5a25820adc04900e6136c4c6896313060c1c21284e30eea395c1a5865508661764790804900e6260c21284e30eea395c1a58433098626344b183070caa176423086570ad20c6c802817d1ce21642024c073025e01244c789b9133626b41808495084a13943ba8e570cae3d2408ac5690bb20fb2032d0410ee50126039812f0092136c216811500ca09ac3634115935626641b384950f250196039812f00ca065408a879f0f46056c3d3c49512f1056e1808d1f1e92176462a82e3092a10944ce84e30dee1dcc0ad89568f4712544c9479f892a24b208ac4e101ae1dd4302838080cb0654039812f130e249c4c18337092a109408d870f026a1814090848b0206059c03281148f2710947064745925a249437689228e5724a4495842122a11bfe4cc84eb134516464c189850e8a2544240c42118cd11fe4c9842113390e0672b8f851e910d2e4c3898d1f5a258a08ac31b02423ccc37f4103893e3ce205ecc61025a3e5468140738f2618bc05e84c706360d8408f816502c2045438880730702162c0818fed07fe1e8c31e4103898e05b4240847f0c321cac2c84073817a1e4c3178195023e0454388816102ca122c03985571e2a18642bf8103063639c2081c5570c3234e4317810302ca0c6c0b6834b1a4e16460e782268aff16442bf82268e231c440124793832a1e34073476f8bea3722035c06b0915012618d87a300910a3e120828e8ecb025c7f683c70d251d8e1958745866a44ea39dc34519051cde21c84888e574004467472388661d74349836d22b91c4617087ac8e0b055479d47038c4e05547ea42ef85f60bba365c1530d951bfe0bf80b7815602da37dcbef17d23eb45c746f3841608ba376c2c70bbe20fa289c433097e144a375c4251d7d1b5e2d58cc88d97052401246c786361bfa333c6050cce094a355c58304591aa60f290aa8d4714dc1f8450d8d1a16241bf858f0bce14ba250c5ab09423f2424e822d0c3a185c0e1851f1e09137e2c781de87c712541b384df0a1a0f8a0e1c1df229102de05b8024838307040e185168ce321ec2d583470d02322c33886170a7d13ee3c2864109f618fa34fc5570c651a760f3807d03f91a6e2d185bc8cff0c0482588608ce733a42de45e18a521782329c7750efa412c42c4647860a05e231dc5691ca90f7e1b383de8897112c72f462d9d8a2fd230dc6810c8117862f08f108a0b1c4428245178a2e1412309c5ab068e082c81a8f348c23138c740873c8bfb1b7489645e38c963aa22f0c7930a9515362a686f28ba7291c7b78a368003000447d456180021a8a1e4c001079101560008054801b0004006454d80021a6a004c0010011152e00087448a0b000428245338002152a298c0010ec91486000869c8a2f0004354450380021a7a280c329064e29c21abc5c50ad215041ab4029862200a205dc34502de162c18a820b18da3cd46588521017614dc67b81ba89fb13cc70c44fba0da155c0f2863289ef16ac68b8bd089af414c3ba44ad84d61f92252d0650ee512361a2814d0c3607c415f83d98a7e31fa1aec4c906b908f637486eb0e0e1c8c11e436398ee)) (q (ReplayFast.packedGroup 6 0x137c0ce89f7149628e420f83b7055a069451c466d97c61f8c61d441b8f722f4a143c2870d1a02147f081fd03d219043c285390a3e14ba15bc21102890aae358822d1f9212741554293810a403a143c293083619b43468287208a2cea143cb4915ae06744fb82fd04c60b1c15b86af16ea3d9408886df0e320a1a15bcb49058e098c5c18b7b0c1e0adc424466d8bda11bc59d45ed95ae1a344478b75033a27dc0518f650dc21d241ef8b6c88370a4c12d8b2b083620e2237c68d1171106e37b8b14882f1a34447417b876e19140b4811108623f5c38986db0eaa1f2c3a7817b0cda105c20d83d708de1142156c19713990a4e25182ad15ae0a4c16f8b3a852706744fb8b4910920b1c13182fd18a21b6c36f8e530e3232145bd829316ea0444143c287037e3f82156c4a304b62bcc0ce89e3055a065c52f42ad855a0b7c57342ad855a2c8c1498b1d20b21b6c729907285271ac433d8292855b1fa487186050ed62c72149c2ad0526231c31485ed1d19160e04281fc85771ac433d8801057616042c1851e9093065c5394839832e096c52f47bd9012304a354c25b16c507de1638288839b079486681cd109105c631090df010a1ef40f290cd03ee1aa463980d902e200920e6c0db01b207340124117822e049401246b9826a3e0a156c4330559014628186b900a11a967848c508b07160c76041139072044a0dac1b3036a1ca2006c6a500190f467a683d11f4123667cc873c91af1c9c16443df876e107c1ef467d863219f246ac6811f8100ce0b48f65086200ca3a8c0d30ea1221e0b58645110e21fa469c6e908d61c4a3cdc30d0f351e2e20f878a91a331ec36d472f8e5e0e0a467cc5120ca1b6a176c3b7083e0bb2465c60f0fd123261888ff891870bf489946ab8cf61aaa174c2c705d106ee00881ba8eef383c71c83a71b151cbe3bb872e8fab447427787d48e5f154477d825280ab03ec02a43dd82da0c6c1ee46cf8a0e169c367461393de096c4ed45318c8a0cd489f872f0c0e182c29844df8d620da41bf858f09be127430948c1947a314458c45178a2e2872355c6b10b561aac2c085bc9177170c2e288ff0b02149c31c85e700f641b245cc5f5096616042bb85270c71223e4479078916b16242e248af8b2e31ca337cb2504b62df2309c5e70cde169c11340a7814e184a3b4cc8515d9075648a8c511285071e6288ad882e307542d640a78c920d1c67b820b062a0d4c7c980d902e2029c0e387688fd710843f548a995ee096c5a648a794c6096c53b48a58bb23d22451cf3f12b90a7617582dd053914c6352853091431a34300415787ee259a06fc1e5007a037c36a815720e1227649e8c51121d226e3b987750f8e395c626893b0e7a25fa333c1e50cce1ef244bc60f0e1d225621089f0912731344e0488f8c6e16042bb852685eb0cc41808d1f03ae08741fa40418b660bd4020488b864a0ca4545452d8d2214b2156c4c120120ab2443c42f0e59180e17e82fb127105760ae86028873427c33643db88720f6a441c5a91fdd220648280a3123d20a64d18829122521ee3088a9486cb0d947cd48718f761cf2436c9d70e7a285a434c2ef138102860508a26859b0c34166485f866a191487045498c4e1522075c0eb0b7d20b677d910284e7161465441ed857e0b04175827104e607b40f5853f105921760ff88599b960e4a428c91318a2250235ec6bd1211202e48e80a312951e86170880a85d30cbc17442938cf61e82147c293051d137e33c84de8d530cfc354484f862a3eaa2ebc68d0bad1d0e34087428ed719e43b5468b86521a2a250c6790941212e01c80c68fb31a043ec44a38cf6128a424c20b0da91f7e19f87de843f0c2410f47a9861a1ea2417c2ff105d0f5619483d4908f0c348b541bb868a06ea020c31500812116193832b065229da420c3270656257a41fc30109d920f618082ff146115be17f84ec85730c0415c456b884a108c5f3451798a22bea050cc51160902766ec85c718920fd4050809d0ad615bc28b483b95322fc437b8be690733a2c00647eb86661faa41bc9f90e7a274a41ac9eb05de27a2209c7c70e9a0cd42cf866d082618147d44833a2622892357c6af228d20b60538234809b01347b74829805e2502410c9910ae625021e3c983084226120edc86f0bf2089a023c3c7223d010e0ed80470086078a401d0f710063bca191d10d02f100e601c83110646208482447ff9226108448841b183ea059a013c02703620bc21a8c9090dee244a191c0390332227c34c831106a20c8c3ff85970c7e1c342e2841d00c224d4875882792be24d406989a490471dd42fece570bf9208634c8038903f0c447be4379807e0de22fecf890bf920766e5885f046106c62b481b087b309cc0f883d890370cbc875481983961cc4734420d841a025a03ac49f093a01d4081406785c2019a40bc6e91ca61b7472b877322cd20566e98ee5091500763c2801c9017009405b809690131ee482c47a18d6218a411385a70f41200e183830514491ffe2de870d0c7d1ff61d883a51af11e0618687808fd7034c87547b589aa053c39d47818f9645a43e74635864a0c9c4a74363841e3bf2045c3151911012621289748073136c02481ad029e022c79984d50072012426d808b035a32dc1b1808b0f021c3431a83ec8f03022c02484db035a053c2458efb1a15) (ReplayFast.packedGroup 6 0x1b8626988d48d9f0b8c84645d5805a15822a0c13f06f5055e0cb854102ae06644a8452d898a14b22a0c1970a82055c0cc896284eb175413a46cda26e37644ea403d83f200f486c459b8eea458a2a0c5410b351aee21189848c7731241fa80990c75166e0cb859a8d533c9c2df465b8846287203dc5830b8a01ec2e145e1876e3fea2cdc19902ae263c0ab859b0bc2196c063466d9a7a1f2a32dc9850c6b3dbc3e7875b0846124c26e45e18072175c4c6893d130a3dbc3e58e570e7a260c2898781130d166e0cc8195121d14c627087751cae44443228169061a150c32a83bf0bc103f619a864504060c240b484e1222244fc2a187730eea1df42cd860f0ae21ca436e83bf0a6203f472f4157832e055a317c493140d180605a858b220a22620e3c1c716c916ee3e58775189a458c5a245b18f8e0cc208ec56921790416723811d020a3c8a2c9c25b13b9153e12d8b168823072c44c4381946e123c51a420f862a3dd410784110b2e16c4335854f07021f2a208c4291e5109b612d894282af104413681571d7625320abc41104da3aec34687e709be25940ab897084db1044136894d08de0b7c34685d70c6a253c4af8601018e183c4ab848f0e1d10462c9894d0b7607640ca831510962574484894f0a8218bc4af41d9862a05bc1a0826b0822076469385268c5f31342fe87ca8b7715042dd45ed8ee60df487a45bb926e25744af85bb018e17b47d78c4d0c0a10444a745ed8f8e0cc40ca89088b77257c4208643126e0654484816906621f1c3358faf0c0a3bdc217872d12aa100c8a8459384da164c4b785bb12e2060c7b3806d80da42e22ddc3271096454420e84930571164e1368195062a212c2a085930b7624742cc89ad0bcf208c8b145bb832a0c5442585bb22c6123c3ba913f0bfa18143078411121916ee0ca83151096166448a85fd0b4f1dd4435459983963ba22c9c84b064e26e42c984930e1d164e302860f082225fa2a0c1830d02346a136c26d04b624e2136c26d03061a047b386bb03a63dc2136c34d04b6012c193826d1281143e085862e893710a424d440184c60cb474784008443098c181873504421c5c14444fb885217142a0863889a31a042d585c28977143c32044998c860cc436090851ff9113e25f84d08443190c39987350e52395c110441f8b321674299441b828e422a1fec33f1cc1004e009800f02bd0c8619082f687bf09243fe877684930e841d583ad1af906966c58d8907363602058c0b1194105ee2a78226806700cc3f381a702f60504019417b80660924286817b0ec606945ab8bed17ee0edc2cf841f032e1d441ef417b806614343e4819d0492065c2c883df066e06945ab8b9514462fb45ff8bf7180a034c0bd41a580660924286819707be06945cf8b3b089e2ea20d2c0330a1a1f240ce81a5145e2d8c3de8c1887bf2a8455581a515090926019864f04920f7c36684de87bf09240d38c0c8493065c1fe8033063a06741ef876f016a164c6e482491d7a39c42ec867918762b1c525841b17690f7e019868d1d76143426f83de88ab00047a043fd80661f9c0198ebb0a1a128c1efcbb5034a308a1edc4c50b0e4452019c03305571a3482242a18556155c12942878f961ba440940338d1a062c0d3803316020a1c58640338d1a00cc0c581a7172a0a1c5cf4033832e00cc31b8605229a1fbc1fe868d111e1abc0ce81a721a60f6c5508c05177e0a8427d8b5685430c0c101885f1dc61ba412282a087b70a1c5558c1f0fd22f22019c197006505ee2cf817a80671a34019818b8b0e10a42e2403386061a340d3803303162ffc5f68bbf04c606745118f6502221b7c38c8fe1037e0b54146418b8066062c322828711162f2460c82c704c606744668a2e8067062c32281a707b62ffc5f6819d034e288c346908f180a00cc5fb43db850e306455583db05260f7a1edc19d050e1ef4517418b8d1a069c0c584c5070e161c32d85d907b6104c525866d1819104e262868d0b0e196c2f38e9705b241fc35881df2032089a1edc18b0852095e34688ba83171a340d383fd0942128c2098bff15422fb45ab8bbf17ee0ccc069819d14463d9436d8e530542062c60281350c3e095c3ec810305c60b641ed8e8888270a1c35443fd834e30341438c2284e3161c33d86b11002169c2dd411984e204647c743df8bda2d8a1edc5770b02147c34983da86d31a342628587085241fc25d865a85771a3419f9147009e15dc2c0880505ba149c83387dc851719ec35886cf057502ce059828a85db086c39442ad8436075a145c3fb07fa0dbc1e2802480870c7c2648fbf00850696143831d0b121a341f084df06d20dfc24f849d0bb2069415686e119720a2c176819715750bb665c81690222212422a83b705da065c549887d083e104c38a42ed8c8a0bec176826310fa1c5438d87290e92080472783de85db0edc5ee836705d911560cb8ab4851705a417d8be3187630cc13182c702220d9c14587150e361c743a4874b07be115404c849920a11b860b481970b222b1c55d8ab5158219140888367076e0bb62188fd71eb10ab615682ed0b22106c5ba8c29089f167c1db878a88371f8c82c841b16910bb6322816905da416436d86df1ca61d6422783b71d8a3f5c5bd444f985a0d9c2188491089d0bb65ba8c2905da30d2156cb831876202461941a58d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x27a408a815714ca0ca443a842909363ca43408597167e39ec7e2813d02721e041e4418b819a04cc0ce89e9022a01ec43a815714ca1a343e487e709be2cdc5998b3f22c610c408685e10ee904ce066894c822b055c0668a65065201ec43a8b39109606744f482ff02662cf40768b33059a394c72481890316045402a418b82ae03345328133167a01ec425819d13d22ce40768b3302d621d424a86eb084a1dd408691550dba0edc7f284450fa503b605a8429010a160c1f58f2901f23c9c313815501da0b6c0f64133819a01ec34687c90fce163c59b8b3306e2456a03dc0cd00f62cc40d3894c80f70334565815714ca21d419482fd00f62cf40e389e90662394c724818902662ce429980550dba169a099c157019a2994565807b167a071c4f483311ca6392409a8133166e1fec59f82f50b222cba099c157019a2994565807b167a071c4f483311ca6392409a894d08823f8404285832016059c7ee81330c7a189c40a407b819a2b2c0e389e9019a25340c58b3318a21b743ba868d09c61e14320841d00f5062e066894d0d1a062a0e3c0cd033a253208ac6dd0eea13ac59a40cd82ae033408a81c6807712b401d4319834e212a0e3c1a7038e255c111c30f0d9e432a0e3c1c704460c64238856d866e1e0436c866888e3069c4af4319833e069c4844223834e24820e3c1a712ba05de2fa9152822b13c4066c157019a05dc08a81c706320504111831508e2253c13590cb12ad11c64258f8712bd088e0a0884b0446123c8b1826b08ee1dd472b8f490bb231544844319822a055c0668177038e0c642cc8a6e86330c640ce89bd092a11da18cc3011096123c23b8543137a15a423886c6838f0c545348b5b038e2d4c2e785fb1e8e44ac0978513086627b45a7887f0599071e5ad8951033a27b43c08fc5062a17f43748775207e138c2058b50822b055c0668177022a071c0a083188a0b123c7dd43198e861c744ab822390960ca42478237027e253a0e3c31512a206744f687430d0207145a985e716a9045653487430d0207145378a7122c61dd472b8f49022a42f20bbc0cd02ae0c640bb8ea503e6136c0e382231d4a181428280c712be158624980d68a0b04bc0d64177863203340ab81c7044614140bb856115a62de45b98f87168a09ac0ce89f30662394c3e38e611c921fdc16c8473095a3b422b0c329060205ac321856115aa2b6c247843121ce08dc2a180d722223b7402b855d0c16023438945618a6600245bf453386520c040b58643091e458c41f82370ee61dd409f81391cae0b247a490bd0e4e176c10e865c82ef06742dd817715a62de44f982f5168905de180853315b62b344e9814b1a3e211c7678f4920821b6c0bb453388d20024194830102d6190c4fd8b4d108e3b3c017833116ce394c2148e490312021415380c901f21ca404c821d1a9114160668157038e0c641118329060205ac32189570a0a031c24791630862439c41f895f0a86035c888814b1dba182c2ae840f0b421c5416445058446257c49b846900131254194830109c2439c11b854301ae44443ba814b00ae15c472b80090bb63d22111cacf16b60cdc4a8822316a606744f68085005e40345a781350a2608dc2498b5484470cdc32790e5159e21dc0b5864304462d5424791630862150c38791111fd61dcc39685730ae215b4303860b011a103c282422392a206742dd89ed168212542a184e10ee61dd40eb86dd0446312218cc157019a071c5348a4f14ee2114034831914de13ee75281f38b0602140f9900c86330c040ab8831063229c4247854301ae20fc2b8856d0c0e182c307853311ad0c661808643033a16ec4de8a6702d21e0442383311f5e156c154871a838f1d0c0e3831909f61a040e2871d0ac22dcc5a28c85027e1ba41bd8e57083a1c9685e85690b891c7634086e68ac30ca42b0848f22c608dc3ba813f0dba395c56690bd0a4a06744f5456186520c040b5864315aa2d1c0ce89f5108e00bc767833116c2394c2148e490b8a0a9c2b485610e511c6e394821d0ac3086c6a444fb838e0c6434081c5018e13ec247895689f70ca411b8135027e03bc4a7431986321d0c5a94319959e254434081c516aa458c3b987751ca6395c642873d226e2d045a785d909f5071e5348069038e1d0c53741c7949e1a040e28a7122c61dd436e8e57217a067429289bc819b1c6c0a080cc821b0ca43b987751ca61b747248189021a392a066c71b02ae03340ce8085201a04d44508a7516b227e472486e91ca61b743b981c70a2621ac5be41c58fb20f940e285a303b503360ab871d06321c6c1558b59065243dc5bb816b019a2e143228561054a16ec5be91250862439c27680d722223b74305855f081e0b2475c87158f2e1c922ddc62702aa02147de8fe08ac32d2c0a5846f892a1382066c6810e2a03347ed8b7c821b442c087810d0ac10f8e21283e28457028c115431994ea26f42fa8319149e408c2eb846f05be29ac5388a7718a21b742dd471d833a1c6e0ab84db114606b238acfdb224917560ab8eaa88ef0c5441184e080ab015c02a8e5e81cb394c3e390411c9206247e28ffd01ca04dc20585d4819b0ca444284e121ce08dc3b98775026a015c09c813f0ebe1b745a5826b06860afc5b780cd12ba11dc218819d13f2392c8858113805a044a23bc60506fa11da389c40f0041) (q (ReplayFast.packedGroup 6 0x136c21685f90bf60de408484e30eea395c2fd85eb0bf2176429b85bf0ad2194461b8e391c1a0e447104109990204241a4878108fd025e05f81250ef21b1c1a2816f03fa1a7480981ff031e03146dd829d02ce051404b91190d421192084d031189a012205fc345017e198c3bc810902c6059414f81f50c7a0a74128824f0b5210f431541098c821de4331834502de07f434e90130c7a07fc34f82410ba204240c7c28f0422045a084c34502de059c6dd818f028a3fdc28385b707ce008a05fc65d018e124c2fd85eb0bf20aac092816300fa059404180910efe02fc39881f90a6e09ca05fc5fb0bf20d140b7823b04ee0a54148856d03ea0bdc29e8211017e0094084849f095e39541fc85b91bfe371c7648dee824b17ec155812503fe0d140b78241052a0a4414b82f7056e059a092c5eb0bf20d14092866e8d8f3ccc3da466f83a236ec398827c8cdb2fc46268bb883ab07544c9466389aa053c799873b024a417414f465d868a13540a78e6f1e661cec09280831b7518ce0508bf08c5b458c2188d748a9722744c1451b90da283a1e0d1110e1e3fac28d8236811b05ac27087731ca61dd419b91110e1e40fc82183bf0aba151430384750a963b74207808d0781182e5f286d717bd17f617c90f705fa22ac4f345ef88520ae201dc30f007502a610880d9078a02a404b4511948a321450b44efa09a1dd2232d11d0faa13bc28884648bcb07a40fe43998732389a2b6c5eb052a15b22f0cf070bc9173e34f863e8adb0a442f7427383d20fcc13945518846268a204cda91c5a102471d450b8816102472285511c59141e10887ac848f142c283863281e3406c02a40b181e202c40d380c681e302c407881a702ae01ec12385d7033e00e43f588288a5b3fd46284247834e175c01c819f120a247c017893281e302c40d3807b048e02c40ab84f101e2266c37b899081e3088c8a5819f066614b42e786f701e215b44ce45cf904e06244dc82b1135916ee24a8c3c8a5b0d4448e4247816201ec0ab8246825f1254097444b892a0132139cf45044d091e0d38929033e144c2968039113e0c3c499891f0c86080c1858935066a09cc3b982470f8e09847b7872902d2271a139c79f09c1091e3b987750f8e1f944e88f6f138d04be211804c816301ec0ab80b1025e031c123844b0b76050413945bb84b6050452e447784b62972225c15700f602c40978247018e096c0a08b0a848f2a7c1238bea84e71fac1ed42478fd62fd2097c0b100f6055c23b844b025e16ec1398053038a175c123859884e71fac0e285d7033a09cc4d1894122722692097c12f0b77050401c441193a20fdc4e3412f8bae07140978053082111de22585d708ee16ec18c81410fd60d8e1b18bf88b7707140ce898f04b2261223bc1c50bae2a8c5528927033a014c4e18a9d153605a421083b71ede01343e58e570fa6110c6ec444b88ee16ec2eb81c50bc2014c2e7844b0282091a2f3ca290dee28ca2f0c03921e5173e0ce827321e516ee0e28aaf0bae2ab423b857d138a2a9c12d8f6f0cda295a2bec19d125111de0e2883a88970ccc7f584e101a61dcc63d8c1486c728740178afa863300e4487898d005e24f216dc30d1fd608dc2708e8500a909ce0ce884a841f0c5441141c784b6295a097c19d007201a2058c07b038e02c4063831909f609cc199819d025e0b6c34083631862083c1edc25b16250d8e37b8ec5148e0ac461c42db88520b6c24a8c2685b73b143748e570e4909ce1ed8c2f07b610a437b8c410d0219bc2c580b505b609cc1b18d410ec10c665fa83190dee1d0c6044319831628841ed8c0717fa18b4158c30d102d04be1998feb04b6034c5898477146d02c6095812f07b6071c03d80b10a260ac4123c1c521ee091c18c854f10a6234432a825b1622112c4ee454f84b62c6218cc6f71d8a1ba4729825b0dba395c3b989e722ce2c82123c54f0dee096c59640f193461bdc4dc40b1825e071c03d8f33038a439c2cc80c9062a212c2c58f75016a02c4170842901e104ae09584c7062e3ccc090817f015a02e4365807d02cd04be03d81c7025e0f6c28981c50b1e125412342b1909610a418c4247838a0ccc0b5857d1fd613842dd80d30ee61dd45fd8a1d17f22eec72987c70c8a19ac18682b1048e1c1a097c07b038a04bc2c7819d092a15f22ccc25b21ce034c19985dd1631163e5f986f7180516361998feb09c208dc0698775143a2fe445686dd221a01522bec3331fd6034c4c242db85ca0b647ba884a838f01ec0ab82db0a26071a1fdc49514b50c66300884a838f055c03d831907b60fec0e38429038a1804208c25b082226ec530878114b50fee0ce83fa88e31dcc3e3841184b6229c7b78a5887f7071c18cc31915390fae88083fa86330f6c5518a9b124e06744e187811ede2a940e2c68103890b6e0638a9f04b6104452e41ed84b629620e3c03921dd062e0ce80c6827b1b4c3944133862e17d4331858d0afa1a4c31e41158f761f0c72986b3030e1ae47f2407b82ae0334532807b022a2cc4099881f00522cfc7c38b2e8267033408a8b31063201ea08ac157019a299443a8329022a04cc0ce89e905fe062c59e813d16660b3472987c71c9232140c48b2f038e2cdc02a88db0dba2cfc3ba87f708e613820e3c16b22c610c40868775076e1f4a09ec0cd03162cf4099807b033a) (ReplayFast.packedGroup 6 0xb3c169c48f12f10b3e270897511362602156c3291f0e04fc11b848f13590a9e4b98297865e3e1c09f8873180509f618b8681052e3f2476d8cd8826713843ba8e570f65043e028810f024221bc2eb8eb1025614dc09986e91ca6395c3b984e3083a16fc2b490bd190104ce1948121062e392413e8188821f043c028819f026612544c341b783a2424a099c145033e03d42eb84e10eea395c4c68973131e44dc197914f0e1d043e0288133018e03d40db8329054e043c15042a786520a6649d82499f0e04fc0d98236836f01440cf893c8267014407a893b00a204cc4378121033e24f414c83291d6204ac29b81b7019243b40c4841d0dd216fc72b8569217a25220dbc05102420c5c0db816703fe04d47a9824906f50a661948121062e439c11b827d819204d40b381b79d62220c179853704fa094c17181f5053104ce79f805081eb048418b816d04d60cfc2f08fa481270484264902f03c606742fa86c901ea445414e82e304de14d404981b702663b9c3ee41b789b206da150c237027e24ea134c48f1f0e2bc20d9cb21091e2c9a0c7cafd091e2bfa0c2d121160901461558050822b16ac33d82a1229103fe0a584e3065203940d981d680a3025c02880ff14c2296c4dd891f034e295408a8a6306561e043358faf0a8a0fec4dd87810cd60c3427085430eea157436e8e571cbe05e409284450bb63fec1e98530822b025c52d8a590d021b5c1168a5d0c0a0fec8b184310bd903fe028811501fe241c4ef89e7034e276487b846f0ee6052c83289d681ff045407f8051047609dc1868185021a09a44338b2101e218142498b1b031e2bc468f8f850ca909a613b823b00a203fc08a8185092a04320c2c185034e2c1457e878105621fdc41290430c0a04d479d8aed190a2bfc120cefb09150616224893c822b03fc0288241022a277c4ec83290d021b5c7dc822d13c2275c302847a822b09dc120823b04d20ca4086810f030a15a4042811484d32bf415886d71f721da457f4115822a0fd20c8c30d0dba395c7ae8e5e821f250c2478145018d0436194830d0c8605ac27090e7046e1dd436e8e57077e397c0bc80550caa195c086810f011214a422280010fa61e3c1de83b70ae904f64a1893d091e227c06340ff80a227944a48b1f034e2c0c88680ff165a125427087730296419457a40ff80a225240d38b0306522c7c09e848f01fd04f627082370ee604d472980ef15ea321407fc1451649014604b819100a204f44e789050616069c4e180ff13a2150c19585730bde271207fc9cf0b56271c1aa80ff138904f60c8813d059e138209ec30902d201440c880971266069c551813d1592191427080d70c1a0cac3b987750c0a1b7489a87df04362a541548728827b16ac27087750dba314455680ff885232f2028c19104ee05ac27087730eea394c72b8051055a190c18591370cae1cf42ec813d034e0b4c194883f1c92087439485c901fe0a9c13488d685a715a450d84290592289c19b80590e1d0b262d586810b8104f60c884e10eea395c02882ad0616195c89b86430ee6394c0b58277122a11242ed813d121d0ab627087731ca6246c0d38a2505fa439c72480c9026a41c42888a1702961b5c5264051832213843ba8e570dba0c2404d8050801b13843ba877302d608dc7f583bf0e52015c00641858b561a042de409b8a4a195a028c19109c21dd436e9117021644d404d809f06121dcc729816b04ee04240c2832921ce15bc724821b0192015c07d829700a20b243938503120219141df40518ee6394c724832902d6052c15389010e5201440428c58852f1a041a9822d05d60b74109902d03bd06160d384e10eea1b7489a83090ee630040c28c0f20ca0ab45e041858dae069c27087730ebe394c0b58bf9180e10c46428bc101de04d423c8237030a0b4c2068edc827b0ca4873883f1c9214cc10e80570279064604b8191052e0a7e24a89c8852f064404b8297092a2af214bc191012e00bc24a892d1552069c54e8273157e45442118ab084e710a42684191832209cc24a8a4084e711241398191061612545218a1f092628fc0c78a130296138c2118a3484e706441a386810dae3ee41c0822d1a36333430e81df05e63bf489e84eb06aa1dcc729851083230c241398449032212546008c3d186e063c5ec814b09c6108c6154191889205ac24a8191052e0ca41988e530f8e39240c4829f05ea41943fb882508e62f5c15bcefb01850a7e1988643061209dc476805509261b743728c390e6a1f140c7834f07ea2f6c10e9016852f00bc22482770612300c4598be90852124c5fe818f177a0a5c37486dd1cae44d488b8dd907ea026408585d90ad20faa14bc0f10c0a0cdc821903f026a015c09b848b07920a5677d882481e33be43e680f10fed06464c389ad06620bd40c8897885231fdc82188250c0a20b2139c2730dae30da139c347005e125434086d71f7233341168d1b0c3a077c1798efd182e2f1c255833084830c3c7bf41bd8a5202320c8c26b07f9063e3138704828b21bc30f8145199104262248108828b33c42d641259bb244dc4dd4109812e3aaa05fc13f07a902f62ec81bc812f065c39f819520660aac05f834502de136c04b8165012204240298eb1053e0a7426581f50c7a093c12881910b5202f42d28c6482130aac05f809701061b1c03e8385018e))) (q (q (ReplayFast.packedGroup 6 0x65c0ac80c6830b096c5bc415982b2023c0bbc19704da255a0acc08f032e00344d68969019e037c4bc4105811e065c48a408f832e0414047815920b2425c36e877509c610740cc83c7131a1a342c385c482b306640068962811f04140b4819705fe05640ab905902221b6c36f86dd0f8e1c6439a877505de458c063814f02ee19141958faf09c619ac30285451dee10bc396855f080625dc1a082bf04c21ca4047823f0b421e643ce82090ece086430a85c7051905de1a6804a82b304140cb8159029a05dc24a80d70c0a3f520bbc00d02ee1b743ba916302ba031a0acc185018e063c24a815882f30cac32282ff02d21dcc3ba877d0f8e1b7435a8faf02f2156c15482ec82b3053c06b860502b2402c3da418f801a05dc36e8735031e06ce1778980831f00344b84185801a458c3b987750f8e1b7482c8177189a25820bbd05912e1041608281970332243a082c105032e044e483825b121104160cb8113018e05740cc890f001a041439c815f8eb60d2427141138332065c487800d032e06648b187730f8e1df435a80ef091e044c06b81458c0a41aa089c197123903be08980ef0273289c6268a0c8227282c62689fc820b242c077c2ef1219027e5698b45013e2d7a067cc4d0dc60bba066cb2117b6307404fc325058e218a04bc9f5146e28b43f085d2807728844fa825b13c1005644a89ee801b003413b80150162055c066803b012e027c24780ef0e86033a04fc2ab013e025c13b8015019a00ec006815709c21dd436e8e5704b62a8c1858657033a14944e140fd8eea1b7412d8fe8819f027c04b803b001a09dc00a80b102ae033415580cf09f6123c077c25b1539033e13b825b15462a9407e819d1385027e04b800d0289025e0d3822304ee00540588097091e00340ab892c812f09dc00a84e10eea395c0bb803b001a055c34c8933011b0b5489b403b801a09dc00a8157011a00ec3a18a5a8077003413b801502ae00ec04681a714aa025c53083010162458c3ba8e571e92195c7f081d30d0217642b486730c71025e16f808d8076003413b80150162055c066808d14aa025c27d8a5a812f11c48b1408d834e00ee0068277002a055c48f400d84ee00540588493011a00ec13b800d02420c5c1558015019a0ccc058823709c204fc3ba8e5704b606744c6897305ce44da046c00d011a025c0ce8277002a02c424787431285025e046800d04ee00540668333016208dc09a80ef033a0612046c00d033a09dc00a80b1011a123c006894310aa252c7c3893a811b09dc0068015019a13843b9819d18f6252a01dc19f001b09dc00a80cd0162025c006803b011a123c04f874304b6287a04fc277002a02c424782ab019a11a488687430666027c0878dd90bb2186a04fc25b2245023601d800d012e09dc00a80cd066602c47f5823701a604d409f80ef04b62eea01dc4f1001b025c1558277002a0334058803b02260a940068277002a124c058400d89c21dd472b825b001a289451388330c860c2c02ac5430ae20232006c4e104b61dd472b86dd0ee60ccc11b81391fd6033c0658203221a0c8c02a809f020a303c3218dd90bb60032082c333046e04e47f580cb0c8a041489f41138076025c1558277002a02c4066818f09f6044c247815e831f09dc00a803b0ba9044e1998237027e096c5e18a0d01fa2f0201dc2ab04ee0054058830f022609ac865818f091e069c48a830f04d6432c4d5803b1359063e19c826b061e13843b987751cc2069c48e84ad1371044e13b80150162044c2478223034e26b47c389788227025c1558277002a033419980b1046e04fc0d3897f121a03f44c04097812e1c7413b80150162124c04b8113055609dc00a80cd09c216643ba877304d62c0c4ec8b0503c212b2089c26b055609dc00a80b108d20c3c865811309c2458c0d98b1f0076277a089c339061e09ac3b987751cc22cb425689e6812f0aac13b8015019a0ccc058846902261d0c34081b5012e123c0c78b1f13be43dc320810f1149025e1998096836b0d340d3813d030b0ccc150411384ee0054058846902ae033426d81b5030a044c75281f30359044e1998469022609242ee8af6836b09dc00a80cd066602c42348223034e0a62094c1291285057e12d82971779044e23482690365042627087750dba0ccc11b813f12ea31440844055a21a015488b9135117e044a0a2c277002a055c03441339d8a28d2094c25b130d04261998237027e2432082c6070019025e11b813f1fd6034c577405186663fac11b80d3027e25da00ac097002a17ec0a2805102660424094815f020a014a094c1290bf60a7406d81e71f1a093c17190ca828b144c0294133810a4032098c7730eea1f1c36e8c510cda2faa087c7bb0f86394c359818700ab394c321816b031206d402a410984d607948668f5b21ae009406c82110da9014600a81290bf63ba4098829d03a6042464e877b19aa006421a82e30d450056028819d0029024e54a8ac9189a2b0a00ac097002a014404980c7021e458c496410f81ea043c095c1210d3a09f2087c7730f8e24d462689248127025c028801509b6024c0878145025624d43958932821f025c00a8051033e249a00ac051033a0052056c6811f910056028819f01ea3cfc08780c702420c5c04b869d036e09f415382ad05ee131c0bf80ad002a1764169813285ef) (ReplayFast.packedGroup 6 0x394c3e3818904ca04cc4f94265885228d42058fc509a2290a0a1c16b0c8a075c3948265028508663b98e531c9204d410c426984d209ae729821e84d3392409a821908dd092604c8006843308242148329001a1dcc3ba877d04921f1c72b86b505de021410c80f9044719ac2cb80ea84130034502821f1ca60824501421f8ee611ba104c429065205ac0068e4903123b1409a807b022a138427191630816101450386d706d2282c504866b0f96395c3e984430d99045617e87730efa1ad4430907113fa41042688a0a800b1b1436880048137023c04d8115043e08241348223053e295c52d84eb091e09aa14fc223043e0a7c55484eb15610a7e84b848f053e09ac275825b14d509a6104808f054e296c5548abf005e314412d832b0db61b7443187c70eea0b1c13442a78412023c82c9097091e1b7439a82ef054e298452e845714a50a9e82c86dd0e6a0bbc3ba86db0f8e425c12d8269801a138c20e826914ce095c53a426984d213ac55c8667151909a655786671515087e10f826884d7425c14f81ed83da29b210fc2a104d5045604789c9092a026c04789c5001a26fc0f0811503e713ac4e3409b813610a4047820903e6087c1538a5b09a2096c53742a7a0b2425c24786dd0e6a0bbc14f82a704b6104c53042a794e21b84533429f815a09842698ac2843f272424784130d02272c4e786310bbe210c4e041f381360824214808f043e07cc195849514b6096c537808501f202643238ffd0db60b1c3e38667151d087e047829e8413023c0068495150105764448fe0813710a4047809b0412087c11184e08137023c0068a51137e057417e84e104b61dd403d86dd1cae098404d8a8685433fd482c429d851a2bf414cd05915bd0a36628911717d204445c7427d84fa0a3412d82979d8a2772146c83513de128c41b427d84c241c428d410d801a08ec130810d15d109b60068a0113aa1cf412d8a0904c201ea111c77504461b74380411593761dd407e8e57137a0d4c08a88e884d72aa4270877d0dca314452d4269801a294453e89bf02ba096c017807b150e09861a9811585ba0452128c9ed1d8a2872124c7750efa395c35a82ef04b608fc7d68a131f7227ca11fc4130d0227e47db8a1684471dd43be86dd0d6a4164177825b151e116c537421f8852003427087751cae23a42c3867b0b8903ae0758fe08433290c50c89e71f5a41c412d825713f10826047800d03c207cc270860d0eea0b1c36e904b20b22af412b8a8e83e72afc84b8ac906d2229a0f0c2fb011e26ec4e8832b09da096c16389bd02f30a4c4e0415d801a26fc5288a8909c20cac12d817902ba44420e9cc7b13cd063e2728773001a275450582fd04b6052c03d906513f9057603d8a790b2e3f9a077d0df067e106c012408f81de023c0c1868120b5053e25f84b7078a113a077c19902ba023c0778197018e06540e9800d100613540a78ecb0c0a063c0f08c81078e0cac7d787cb0f8e395c32b8821084224fc4b2891102d2412c844849883c3057404780ef032e031c0ca81d309aa053c7658605031e444c18c898283a7023c07781970d5e031a0c7c1971296065448e815d2062063a0aec08f032e03bc063814f02de12fc21984d50fe215e41e1877081df065407740458246130c77a845f0bee01120a2c96512de23644b040ef828a03bc0ae8197127e10844a0415d83a605740778197028a023c0f0802f18a21b6c3e38c4d0842320420b897683c3065c211899083a703bc0cb8145206105760cb81450ffe03be0cc81d301de065c4a58197011e003449c8305127a444c27186050eea1df431b815c83a703bc0cb8906831f14ac4cd40ef833203bc0b48145032e00340c784e30eea1df436e86b50a96314488b9135036e266a0c7c96512c6028c7f9910a81df06640cb80ef123902f62498641017a13720a2c197028a241c4a5818f032e06d62118940831f065c047818f033224f20c7c00d12720c1427187750efa45340aec6b51292412c3d24145832e06640da814503a607840ae814d0682074c0cc8197031e1aec0b4830306561f447d78605057e098424c904b0b4d063e047914d032e15420aec18f02ba21aa0f3c98d019e25fa0f0c145032e0d220e9c197001a06320a2c1b50332065c047800d09c61dcc3ba877d0f8e1b7435a8c4d028a03bc0b49117226a06dc4b9814d0232395c36e84bf229a26343cd84a70c7626141b78f6f0e7625420dbc3030c8a0cac3c387a481df00340cb84e30efa1ad43b987c7121e03bc889825b029a18147ea8908828b055c4b18961028a444a0dac199032e00344b881b5084626920dac98f09c61dcc0ae874d1302096c0a6834112be12d40f289a520e20bac064837d083209420c7c42312ed05de405899a82bb1dcc3be87c70d6a3134177898e82b32be47478b4e820b0b1c24c408f832a023a071c00d15d62eb45d180e3176d023e0cb808f031e041404781768253096c4f9411384b6255a047c113197e023a089c197001a031c8b187750dba044c0cc87a68227065c06391630eea1b74082815720b2044a082c73f011f04140cc808f032e04a44ab410582b206640cb8105011e00344a189ad12d2261c0da815d12f106d61958645061205a413182ef058e1cd410f886309321c5c144899313561764262868d210d05660ac808f032e063e0cc898682b3)) (q (ReplayFast.packedGroup 6 0x29745618105152104566d48e3b03da1024285838281d710a4268803b800a0454075822500750a3612d8aea844b10a48a6828d052e2344112429780f609a414b807b053216445a180ff16950a6603d8b6b01fe2df214bc493031d0a3613e82010a9d09f603d8b8501fe2dc201dc0eb022a0014214914d04da0034401808f108a09f401d859104ca1bdc2c9426593d609944f8427d8926177424982b913f109b64fd8201147903ae04781150852229c075842303d903ae00680eb221d09ae23b8a7084a3003410c8a50846726ec0a1c25b137904560028233022a10a411286dd0eea138c36d8e531c921cd4006914d10d6108c17f83291ca606243e3823b04a20bbc135859115de050c5ea426b9862199c5e8425197562e9c5718bad05ea16445c44115800a00341198429229a200c08a8223892609442c8832902d60034133822309c6108c4ee8a3d1476284432282ef04c60b1c39a8707043a318a111c00d0ee61df472986b51c9204d411142679416280c4fe82658846052c2714251948e28dc52282418846454208ac329001a08dc27081350ee61df435a8223022a2752119c429011e00340f082250dba1cd43ba84e310d6108c53f8ab305de164454642258492442a0f0c08f001a26fc0f089c70926108c4e58591046627020f0c08f001a07844df40cb89c21dd436e800d10b62b7c567864722860ccc0168feb046e032c22a415182a2059a0e9c173029d03fe33f88108143124c5414005801a001408680a101fe287c57e81d317d20a3436e877509d62fca0e9c00d03a62d4c5f982018666034c21190ea83a710a42498bfd0dae300c19b8bf3084604a603080eb8b2e03ac00340ff892a0282066cec509d62d3a050c005001a13843ba86dd01422e4c50f8afd0c8e074c14640a1800a043427087750dba003409480cd143603fc0028129001a043427087750dba033450d8e5710661dcc3e38e5304c2028419b90430e1e209409a86050c8a1dcc0b58a1d076e3f5c1208a208253001408684e10eea1b74006812920b22b7c89a81d3813210a4003412989c21dd472b87731ca600344ff8fad144a0da4128410d811e003454e82250ff103fe4f687eb143903361468298813f394c3e3809b8766410a002c09b0252027c066810d000a03fc56986f7162103fe002823b04d20a4c578400585fe0ca482c86db0dba234472987c701fe1dd472481890cd6138c8b1825f00ae102c0028708821b04341328b2115a6074c58487eb1621074e2098b11163e1eac762410d821a2c841308b1f0cfe138c20e84d0821b416484b86db0dba394c39a87751c920bbc2709163026a074c10040cd801a2b940668aeb021a01ec0c2c6f715c504360068ae5019a2bac24a80e585fe003427087730296419456e40cd801a033457080e500f61fac57140e5892a0432066c00d08522b8c268807b1d8a0ac42098ae8813f04a400680e504ca063c13380cd04b606145af809f005e31445bb86dd0eea14ec12b418584b609f417f8329030a314436d86dd1ca61f1c3ba8e49031219a413684e2830b0a4c5e340cd819a061412d8b5f013e00bc2518b76819b05ac194826b019a3ee414b8bc706aa2f3a066c29301990a5e1308fb917b109ae15282c7020a033443182611835099e12d826704fa09940c7826b085200345a282970662095c5bb42978652394c3e38e490cd211cc2c88b7284fb096c134426b847609a417f832906d209ac3e883310cfe19a472984e31c920624136c473028509ae1498bd884d30bfc17780ff0e65099e132826704b62de4194816b08261a045bb81050dce2d12133c42909a20ca40b58369187a04141498bda820b0bfc131810484cb4164112c6dd0eea11ba100c201043e13ac1498bd4843f41c45e641d383a608061308fb90c15074e1b485ba81cb04a4194800d0402074c44882251736442c017825b0db61b745d7807b0eea09842718bb101ca233c5c54201825200340e98201176208641b48baf05ea0cc48328b8a840310a417f8329001a096c03d8261175e043c32b85690591074e24a818f85fe0ca411b84e1026a1dd436e8e5f0267042c3c14129826604a44ef8495001a275417d8329046e13b42708135058e1dcc3ba877d13ae394c72b86b520e209f40e989d2825304cc0c782011456087c1048128843f13ac51a420984121dca05fc2c7017d082672982088403096c135821f1c9204d4099820113de099400a84e284cb1dd472b8837010a3f8434684bb02cd080672483290312063c17e813302d6082427084e322c6050c132835304c2080413384eb04d2098c3948643147509a636b84f684cf1b5c89e41438f8e015c0b586450cd619a4205854504d21ca40a181d704ce3c2a134c205040e0082132ca3309d628f2111c7c706520bbc042907101f2088c50c42098f8e392409a8329001a1dd43be8e570d6a0bbc13e90711432283c43686a70cd1063e0998329001a28140c78135092a08da0c7c00d140208240c7821984b601ea104c4eb1405063e0068a050eea045472b841d04da12540c74133801a10a409989d513be082439987bb05de3eb44eb825713c908261948e530f8e0624104829713a508264ef820909c6458c4f086d713ce40f44ee4209801a27543ba8e571f5a0da44f2413384320824271826902661ccc12d82ef13e60a4c50941338652) (ReplayFast.packedGroup 6 0x344df89c709d61df435a82ef02f1000e0478eab000a0324006803b065206243748e531cae1ccc21480030cca17f4139811505de026c12d89d704ae1a041ab89e481370bbc41a823f11b63eb44f940038852032419481890dde1f3c72987330dd2395c001809b13ce274c37b89dc8137003412d89fb106a3f142cb825713f204742df400381920ca40c48e530e66003406c80db00062754177829313ad000e19481891ca61ccc006809b05de10a43748e5706d202743e686050196049c068833f0836000c07740d19422090450b40cb8526285c7d68a12813b0a4c50c409b86520624729873305fa218437787cf0dd2395c0b58a0b0c8a1f3402789fd05521c1c1b4821d217a2822027cfc50b2e31f201dc08f137607841398142802b1f2c374877501361382002c08f09b606b4027803b002a001404e80cb01a200be00687ef11b60a2c0f6864302b200bc3f58ace82b305ac5c78b4f17720ccc762826302b21ba20f6cbef0fd62d62065c09d009e00ec00a8005079603443f980fd15fe124c06540fd801a10a4138880302d6110446d86810fe6038c32180fd02022d445dd8bf50666080c098c26320523212080c201084638945aa40fd801a01ec0f6858c81c72fe41008b5881a30014104803a813b013c01d8015000a2874104820113d9013e04780151386295401d8a9b009e038c04e404f811e2a6c52a8261154600bc0718a9880770054047803b009e0342072c5730f76027c2a140d184fa027407280d101fa2d445f388d10a2d03f637b82cb169d03464f68a1b04b2287204eca5514d22a6454d80fd09d5013e1248015007609f419b864504d605ac002804f051604c442d8af9160613ac21083b7059a1dd487586fd00c21cb472986dd1cae03442a2904302020272145c36317cd04c619b856b09c643ac03087730eea04c420786dd1cae221c628849d0ea62fba098c77320ca04c213ec63317e20af45fd426b849200ec00a800513b2286c5138a1d066e19140b584eb08420edc1aa87730dfa1cb45128e53208611d43578a20849300ec0478015138604a652a8a9918a21b743ba84eb1535039656786f715f500ee094808f000a005401d80e5001a453440181d7a29a12fc1e5826b04922d4457d8bf9040601545fa85911776075c36d87bb0ea509268a684bf07961bdc1248b59084601542718b550f521dd2135cb5b04022fea072caa514d20abc54d403b802a0014072812900762c1457d8249866e12fc8a68b030846138c87580610eea103c3cd842f1ff5086e72987c70e8100ee1848429097e0f2c8a6803b031e108c5fc805517ea1ea43e586e905210156322849300a907ce8328330831f108c5fd412981ca00545138337001a0054214865b02510396047801513862a6c0478a5501c710a4211803b89c61dd436e82492269005600280e301ca07cc00a87ef031d00560f980e501c600ec0028613002a1fac2c94015801a00544e984e30c221df44fc86b5051620d20f9c0e501c600ec002808f03e6086c123c08f001a087c12d8a5114b213ac3be86b505de236c529421f949e0b2c536421b811e00ec071818483e726ec4e281c7937a03f40f941b9a1da09148874185838e29aa07fc9c5082226f2072c0e30076023c10d8247011e09ac07280ff030a096c3f587b1162d061614b827c81ff003403d825b030a0a32072c1b901fe039412d82968373023c00681b9043e2b82135c251020a295c134ca4f14c60fdc52c4247821e0894136842509c643b48878775048a395c41b421b81c6086c00242258bce27ba111c07b0dee280a10dc08f0c6e1a343578605111e145410d8223044a138c20e868d0b8508963b9877d0f8e1ad47d782ef1151088e006807b03da06e210dc8a70ac209aa071c00501c608261a98213038716ac0568681094e12740e190090b79043e4dd89c5138e0d544e740f194fa13ac53f40e38076001422082250412013c07180f101fe05f43b9877d0cfe394c35a8e4905de04d48388af481ff2c1c07f8b0e81e3086c111823b0926039413480f109c6108c5e28591182103c633f82931795039660a80ff1849038e17f832902d600340718ae115d62b8c42b8ae9084a191407283b709d603c4166810f21da443c249872d0296394c366865701a2172c3c98e4881c70034071821f044731442128ff2843f2e845d182f509262e1c2c88b9c81c70bfc00684e101c61dcc3ba814b0dba41946288b8684370bfc194816b09c215bc11b8775058e04d436e8e4b2216314413c821b2252087a104c00500760894006804f1006091c10484e309c210741114247801a27545008a0306aa2822112c08f001a07840278225020a295c5318a5914c2194c2754105820a08ce21281b6820b138c3ba877d0d6a0412112ca5114fa00bc54341b788462a9a082c6dd2216392c0b48c51036e2aba075ca5118a229f2027c4c10c6e1a348a385f305761abc123804f05b20b743ee84351ec100ee002800d085200ec138880301d6041208ac00d04322752082c105085209c408a818f8fe6063c249829904020f6a0f6c20109262e9a0dcc07b001a439c12d81b8822b00343f988db0d0204540f6849313ea080451b41ed865213842768773058e394c5088ec513d5045603d862f1406034c6d44105885209c4047823302d2023c3f988db0d02094408a84930a02)))) (q (q (q (ReplayFast.packedGroup 6 0x23c0068935124624b419580cf091e249488880d7013643ba02bc0e50e790086322832902d6458c218848f0ee61cb42ee90e72222035c11b83b707720eec02b8545004100260028009127a0034001807701b2134c4588009000a023c493810d0f7602b43a240d981b2001443580c6821f031c8b1898681b301dc0048005000600343ba8e5711620364086c963131a0d2c1818d070ca9036600280c70ee6394c006808f001201dc3ba8e57000622c4493834b190a236c4b940778012001449e808f00120014001800d124e263c1c380770f761f0c3ad84e30436261203bc98d12c60c0c1e5834b226e17646818055018d002603b80050012040203bc005001201dc4a5800d127203643be86b505de236c49d4077800a0024047891f00ee04060da84e281b300240028003011e003448f8939128603644a5810122c6031c1c386e112921bb449d4101801a24e43ba8e571f5a0e1c4a440d9928611bc03bc329001a180c3b9814b1ca61f1c49d81890cd609148328936806b00d40d7854d00ed03365b48fb9179d0026001816d0012192408784d30c3e03343fd843300de05240a740cd8012043c066800d000a036408086e10dae086412d810d0dda253a087c0cd001a001406c80090202023c06380db021a236c087825b023243fc4a78e530e660bba08cc1c304263bf2087c18d0a822582086c68104b6255c082c5ab045a16f430b861d07e504064b78101018e1b5c12d895c82030bf407e88db01ff02fc4bf40fd86520bf44d5848f09da08dc873825b058e04d4064895d20e225fa078c3290bba1384252895c81b7017429940c3865225bc4d581e722c6123c3b985dd0d59002606c80cd05fa0014001800d01b6031c07880091a0616442ec80fd0caa096c3dd8d1f1ca61f1c0618295129d03f6322832902d60bf44d1880712de25fc1778263058e1ccc39a872907aa40dc3e38717040a081c09b813b0b3a3ebc14486090381002607e80090482267207ec2fd001a25bc4d5859112fe125437c40f1800a036c06380d9000600344d28971137203c44d68d030b221764421898081e30034002802312e1036e06c80cd05fa001400183cb001a036c12d80f100aa1542078d15112de079c4ae90650926120a06dc329134a25c44dc805d135a048c2118201092643b408d895f019204d409f903b02ce10544c0405d80ba458a06cc387000503360018005070e0bf4047800d124624cc066892d0246118427187750efa395c35a865504b60bbc2ec8921124a118c0f2888903f103367d687c3005f1d6c23084e28047108c0ad4005833a000e00180f1000a0f1c27187750dba152a002c0fd011e000c01180f102520334002800d005e02b406c80db094e1274093815d08bd03f60478003004603c40948005019209f419b856b21d50336078800300460014064800d021a0a7436d86dd0dca394c3ba87c5207e0624271827d06660334250828b08421bea066c0cd16a103c604784db035a043c001842901e203fc082868101fa1fcc0808afa820b09cc07fc00d0006008c08780f1229a200c0eb800d000a000c011810f01e2453440184bf0852032406c80db024e03fc19b903f21d61ba436e8323013236ac1b78025086e1e6c2118bf881ff12fc607818f01fe138c06587751a9a02ca07fc18f10362f0a078c10f0006008c0b48005019200340788803023203fc0828afd18022fcc5a9864306663b141018e530dde422416b4119801a000c01180050192200c08c8273022904660b4800d0c8a0cdc81f8feb0dd2394c36e8e570646046482c8afd18024224813865682332e4c0c88b96822b303c6019097173103c6064800d06d2104c07881890dd21b743f680ef0dee1fd42c7410f8006023c011800d14f629544938a9b021a0c14214914d1546108c27187750dba395c89a8657050a02642b4876c820b416484b86db16b2394c67f40ff97262e5c03d82b119fd03c619b833316b503be03d905916a5008e011808f1d55008e04780031386276400280c90046286c07780f1143a10843f590eb13da0cbc3558a0c81e328941aa828a81df000c513808f0006270c19b8023143600140648a1d084243aa011c0030046289c04789c3143a080413989ec8047023c00189c3000a032419b865b21d5000e04784db035a0014011800281d703ac6128c1b11b62f2a075c4a10d1a30744478bcc8047032487390ed083a008a068c68d0b89008e00680851fc222241ef40038006008c06880eb011e094452b80ef01e2298484b824714b503c625187ef14a61c4452d40ef811e09a2075c08f0006008c068818504b6087a068c08f01d6295c52c84eb0efa1ad406840eb811e03ac0778fb9094203c439a87390dba1d6c62881b709c503c6177823310f62a2a077c08f020a03ae00680eb1d0a03c2068c08f001a2944177829314a5032e0a38118804710a400680850b063f8477d8889004500ee1498a948007023c26d81ad00060014064803b019603bc30940cb81920ca40c48e530e66032c06880ef884a43b2068c00d14020bbc0b88a0e81970ca40c486ef0f9e394c3b987330dd21b7400680cb09d623045018fc505de165c63e8a108197280451982ef0f9a3f14507809b8c0a22ba01dc003011e26ec4e2803b038e271400689bf138e13ac087877d0d561ad4434403b811e000c4e280ff011e) (ReplayFast.packedGroup 6 0x13e083827480870c9c2ee4009865a08f2001c02f0006067c021800900ae252402780550f861acc3ad84eb10a1015e0178057001224fa021c0032182010a02bc04300064304004804f097e00bc02b80c702021dd43d4894880af000c02190c10012013c017886b0eea252472b8055861a19542ec9152809f000c0cf802f0012241a017c02f0c9e002402180030d3219042ec85f7226e1f0c3ad84e310d6107406388ff0c7e17143918594805f00bc02780090086000c00690c10d3219042f4863f20da18142ab875d11fe107427187730eea1f1c36e87f718a226644dc83f30d35013e02780090006067c34c86410bb244dc0af87c2809f000c0218009033e430448d402f811e000c0218009218224cc001819f011e1a64320802f0bb21f0c092402f811e00ba021c043009e00244a1404f8086000c004804f033e015c48390971291013e001819f0086002402b8043009e00240018695011a123c02a894b018e1524483893b20b2190413186db0bb2410473f405580860024001834d00a9023627087750dba41644834055920e04f4150404f8086023c00181a7123d010e001819f00860024001808f001a013c49689ab0d32015444f87a3011a1eec3e18e530f8e1d6c81f8fc509c6102c4ce40558d3226ac48a8969018e2674435820106fa1dd44ab904b0e5e37ea027c0030d220c4c0218009011e00344968969122a05ac181914b22de0754062899312ae1b6c05182030666321c3948263218a25e2021c4950006067c00180090d32010c027830900aa04440024055801a13843ba896f1cae19042ec86cc809f0024021800d121613843ba8e571f5a246a021c0030d32452c06280431b421a6431f87850452188c28f8e428087000c8a580430542000c1898ff922961a641a6808f20fa113427087730f8e013c06381091211013e73e88931395010e006890b0a5a2592004c1a70005001627784e08007010c00180051279000e0218009009e001400183c70c21000e002800300862632001c003000a02b4002804f0086000c45b8f3d0bb201544c38003188e15a41f140558132078c4c3810b091e18b41eb8756809f010c00480051305010e002804f001224fc06c804f000a010c02b8055018e000c3ba8e570186340c2ec8f4912910366275894080ab013c0028009127e05f400680431de20154027800500ae000c3ba877d1cae1ad443080c3024625247a485d905060a042318889092636b2061c9491f5a250a021c0050006010c056cccf018d010e00188b7000a013c4a180ad05f60154061800d0006010c194816b091e458c21884ed0ee61dd422c868d1e7a37846ad85d904fe0f343ab40c3809e0024002893e815b00140278057801a24e202ac04f011e001448f404f809e001402a80090006333c02b87350e72395c3ad873d0dfd015e056800500060154667825b05de015c08686d70dc2253a02bc057015a0bbc12d8005009e000c02a8ccf084a1844271895d094a25fa056c005009e00340018055199e25bc1aa8966813f1ce43ad84eb1255015e002804f00aa023c04f8057015a096c177892502aa189c7ea8920815b1cd439c8e570eb61cf42758ab6813f023c0068922813710941b384951e021d1c22c8496809f000c02a804f1a061764002800d0012015c4b28999108610fc3818974809f00240028993001a002402a800512ca013c36b843e809f001404780030012015c2be89991f5a177c3dd88430f8e043421f804f12e9015e0018ccf00ab000c0c5809b013e0ca4001805500ae030c17e800d015a067446d80cd0ae6096c631807b058e253a056c09b013e0ca4001805500ae030c17e800d000a1a047dc80ad0b5608b425486170c3a416c17981df0ace15a4066835518c6259c1638976819b03fc4b7409f8006062c0018009013e026c194800300aa015c06184410cca002400680050d023ee405685ab045a12a430286170c3a416c17981df0ace15a40668c6312ea0b1c4b240cd97421fa4075409b811e000c02a8057019a030c004800501350336004808f000a24a2061c31f1179027e0ce843e80af015c02a8003013e062c001800d0186036406680db01e1033600680d90476036c3408fb9045a18143f48bd906aa033206dc0db033a03f206cc21901b22ebc1aa8ba481b30ca424780db046e04fc7dc8b8c8187000c00680430cf2030c25080d901e3067408940d989920c7c32f85d906520bf4218848f22c613b43ba845908a609fc6f040c384b6128403d409f80ae0154001818b0012003404f80c301b203c412d8b5e81e31a047dc822d111a2f1a06cc329091e036c87382370192096c09a813f16ca41c45e540c3974214cc5cd409f8012000c0ce84a1087d015e02a80030316023c001800d00ae06744918077925a01744994057811e001425090ee80ab0014063807701860bf400480d9021a015404f8057092603c204fcf87001a0b3c0a281e7013e21c202ac00905fa01544cc410d8012266c4dc90310c21036645b800281870024001808f125222dc04dc9330fae184203bc005018e0bf4004800d00ee026c06c810d00ae030a086c9ad01b626e206cc99901b6264a04dc0770012000c04d80d91f0e00844bc80e58d1a148c312863e81b326b4247852321ce0324441804a81370ca44cd89931f0e096c291848f12ea254c0f883c080ef)) (q (ReplayFast.packedGroup 6 0x1842b584e30eea00bc82982d9062a151c08a402f800215ac00f80030a1a19c4016820b004630046078bef17f219142a382d9007500b6001801f000e000c00080610ad6138c3ba86dd1cae00b40118061000215ac27187750dba1dcc0298003003e1f1c729820b0ce214346078b9721463544412904322860b6487d8efb026a042c40e81c8803f00bc02f801e805f000c0118181003e02d42c58429013900b6857804d1fc9007e000802300c2000c2b584e30ee61dd472986dd08b2007c0778ec517ce2fcc24a83670a3a2e4418a80550862321406c845108fa2eea00fc02300c200042b584e30eea395c36e80030f92038c1868dd90cae3f9462485d90ad2042c04c80f2800b0ca4249886b0cfe0b6a000c003003e19c4011802f00c2007c00283cb00061464000841d0b161a042e2400186520bfc0b490ed09c61dcc3ba8e530dba39248858e4b005a02241b586bf00020efc32188851d8a237203cc20f10d500ae2868002803f007c015805f811a000a015c003010a073c2c1909506ea3bec232401f8006007c0768096803f000c04b80070046136c0c084d9012e000c05a82f100f2107419480610122021407c80c903121ba436e8e4b0216059c02f802b1e36007c86d814f016610d42bf4079800602d41e5832900c20bfc0b4802f21da138c06487730eea394c36e8e492216392c09a8089021600b405281670d7e1b0c03c807f01ee02440008795015e36ac27f84f9077e10dc07485751a7d025e0118005812e1074194806105fe02147f080051b960f7a04bc06109c61dcc3ba8e530dba392472581350265019623583d11ffa0bfc0b4806501fe1b6c3dd8f971c95019613c827b19c500ee1db806102d2000c0328e750135008e0018023032e001c01d8a9b153210841db8671154a19142868aa300c205a404b8a9d02b6019404d8d4714f5025e0018023000e065c01d8a990a1a2a8c54d806100a629ec27587750dba395c8579143009b37646e58c90800f162c05a8429039a160c35480068077008c0308003032e19c411984e30eea1df436e8e570d6a392c026803b20a6376418a8097151229f454084451ff60edc53f4097a12e035c1958abe8077000c0cb80610466138c3ba877d0d6a013436e910b0132143455b8aad00762af479a856900c9013603086dd1c96042c72b800300a600ec8578dd91b96323a01dc0030a1a065c54382ef0075008e001804d0d02126c0018141009a025c001819700ae1a04030823301422a8c54d8a7b061a008c54e87f3017a2a7a050c003032e015c340806101fa1dd40508e57150e376485785d91b96160c1f28f2503ea0e4a07ec23309c502863be86b505de299c54a832701ad025e001819700ae1a0403088db0c4218e42ec823309c61dd472b8dd9150e147455e404d809a0504001404d800601342c580b50852065c2c18007080e0254753808c809b0134050809701fa065c5348a99154a120454d40fd8ec62d6c1968bc2812f01840cb810100f629fc04b8a888143000c3e480a1032e29a45528a9b025e2a72050c0a1032e01ec53f82af1511028600187c900c2065c11980fc809b02840268591032e29a45528a9b0c6a2a7a026c0610b22065c119804d020308cc42284e30ee6035c3e38a7515923dbc55b40a180c2000c3e48591032e08cc02680fd14d22a9454d844b1539013603d8a7f1512028402640fd908a0bfc0b484e30ee61dd43be86dd0d6a392c82c834f14de2afc078c27901fd03ae00f810081af0c143ba8c950ef9001600286b9046d025e1fb8a7c80c3067403080030d0202142c18fe109363bec42c4061834e025c51381971386287437b89ed066e000c32d84e321d61bf40308773019218142cb8e530f8e3544129904302723bec09a848b144102767538007078a101c2c14097820e025c04e826c812f041c001809701ae03c410580eb1eea162c03981cd05f2099a075c09701ae03c40d381970006042407e80ea8213025c06b80f1020e0ca421284e321da443c37e87730192165c3028e5304a6392477d813502120c0407e848b14890426084800281e301540784097820e0ca40018097016a10a400380c9207e1bbc3e78684812f035c17d81070006025c1128a290846042204bc0d705f6041c0018097084a042627190ed221e1dcc0a580c90b2e354412982b71429025e06b82fb020e025c21285910372099206bc645020e05ac00180d70b1602d4214808d1d4e001c1da80c9207e439c46987cc81af042406b82248213042406bc4931f0e1914194816b01ae3fac11b84e1222211d43b98edd1aa2103c50841098c8a0ca40b5849301ae08dc021847509ce27c2083c197005e271c40789d101fa108c19582af139e138c88786fd0eea395c85e8f490a52171c20f870b04bd040608b884e81ff0cd4322880c8137109424a8ebf06ce026c3ba902b088a3292032c4251d7e0d9c03240eb9402286c41e8a29138a010421180eb09c50276001819701fa069c5138a4d147a274421184e30eea1df472b86b51e9242f464d85d90ad20fb404e82c7141503f600187e70d1a02142c18efb10b903c60cb89bf0446282a075c14b141d036e32484d308661fec0a4815303a6113a06cc48f0c5902ce25f80b281870cfc7e640b183de0f62047c2fb03ed0236214860080af1a3426f402f842e00ba02ac2770161) (ReplayFast.packedGroup 6 0xb6016800b002a13843b987c7189a2432016c00b002a000450c84e10ee61df472986b5190a0bbc73e4029800a0c4426b84e0804f009c0148002805703742464027800a005426d80df0359008600a8eaa803306640494011823e00443d04015800e05b40028003001606540cf802b005e010c1958015124634e42d989250c1e1f5c37e4015805e0014001800b033e00ac105831b007200047c38015005a04b401389610bf6432c00c863d05c609bc77083f0802b002c0178f87000a05b40018195033e00ac021801f002a34e42d98975004225e200ac0151cae19144b789690602195c32a848f004206f2021c963124e16cc7c38972805f0014001819f0056002c0ca816d000225c449a8d390b66260409f903106f500ae015801f032a002c01780cf0086009c492800500060654005802f05f6007c13b802b00860244013809b0636048c10580151cae195c32a85690bb208c46e58462804f000c18d802d0156048c26180050416009a021c00b00ee002c0678003000a010c02e90a912f1010e0058003000a42a40f3402f8056007c00181950016027402889268057007c005800500060654105831b000226e449a830700ba26b4261819f024600b44c780ab017e2604013c33f0196047c7d98150803f00ac002c0050017000c003884a800b00140cc802f004e002c00380430656000c00f800502ae24243e4804512b9010e003801f12a100be003801f0002257a013c00b003e00140ab80071212009c4ab401f803e002c0178057000a055c01783350006001c4258043008a0abc4894043800a055c017805f000e000c425804300c201344354061a142246a021c84b0fce010a02fc0070006212c17d83350c8a017c0b4804d004e1384271847f0f92320447287d10b3e19a4032899080bf14844894057800e0abc4c24055829a0b02026c16905f60cd43b987750efa1b7435a914301e20d3a021c91b004e26aa017c005033200140ab802f0016010c19380070006212c000891d008b035c43540438002001c4c7402f801600140ab80070006212c0178001000e1f244dc402f800e00044d6891d004f025c82c401f83320012005c195000b001c0028921000a002c00f8027066a000c4258905005e249c01489250926225a017c003109600bc03c8922805f00bc472401f8006002c002884b120a24cc75d87c90d1a248c496801f06fd009e00280011269002e0008005126a0cd4005892d012200140008935033e249c49483f71255002e001884b000224d41f789330636458c247805d0eea1c3c4918e570c1e04840cf89251f4a229449340058006212c021800109b600144af8f87009a253a002c0430006212c013800b088205ac19980450c8a1bdc7c3805506a200544bb8029061a0efc002898480ab000c4258f8709b625fc026c0290359010e005804300060c6c261812302fe212c000895f1f0e01344a7404989263bb2021c04300c1011600082011349010e001819f00160d8418d802d0246010c0288045086e02dc7c381b9009201f40a840519f0e0c6c016812312e6013606580b702a2018c4358ad10ee5010e000899b0fd62692013c0030f92002e0218027001601ec4ab895d212e2422005c0270086013437b899d004e010c005804d80021e8c4d6891d1372003418a80550562458c6428775095a2602021c003004e010c026884b1a72014437b89a312ce01744ce404d800226b44dc80030002212c69c805d12e1010e04480c7009a01440cf804280a301ec4ab805d12b9010e04480c70c8a05ac0058993130e26ac42990bd1e9206e402185d9079e18f4302828708da3be2005c0890016031a026c089018e00044d6895f1372000c02e9163091e0ccc18d89710eea08dc0908e57027e26040cf8fa5114a263a013c4db004e452c0d68387004f000c26d868d0099002e8b18c7b0ee50006005808d00ae003402f8001062a192426d8051068e16ac0538c6d041639e42c5857b206a009c2ff86f30aae0a3c33b849d0f5d014602b800d00be136c0008fd100fe190c02b800d00be000442584db00a224a449587d70d021d0c27583b7125a1dcc7eb842d1a89014638e800b00f6015c006805f0002212c3a18051091e264c3f5899c80ff002c03d807f064e015c006805f0002212c04f8ebb0e8624cc4bf85051355027e02f80570002323449989990fd6268a03fc057001a017c00084db1fa2017c000807e80af002c02b808d8e7e055a02bc007000619c4005807b124608044b3400b8016000c0c18f670e7e01b2005c007011a001c0ca80030142015c1b0800b1252236c492809f05dd028602b83610016236c42582fb017e19c44ba894f0fd625da02bc0890006002c34080c700ae1b9c050805d125a017417d80bf12f1028617d827701370334499400b800e0654005800306c219c402f807f878e138c3b98e5300fd002e005809a813b263402e89868137017c13b809b0eea395c1a5409b8112043a04bc6dd0b35002e264800b000502461b08002811b017c75540898072000a03fc565124d0186425800280bf1a2419e90b10005014e320863f0f0a17dc159852e809b10b445a403b8a4e18fa017c59f125500b626190dc804705ac098401f8bb2123c4324009990a04fc0b582fb058e098c0044007834e0006001801f000e007c001850d0ce200b410580010046))) (q (q (ReplayFast.packedGroup 6 0x93c2cb8efb087100be8b783110d32008436d905900f200bc34c8052800b067c002404d80a2026c0508071004e01ec340805f1fc201340a081d100ce0674044819700c202447c3869d00ee3ccc01280a904560232026c09b004e3f840df80510d02017c050807100f601340ce806f00e2022405685af1d9e181439a863d0e2e176404740518136009c02880850b063f840e88efb0c8211942fd877e8123024412d814100cd014604d80a1004e01ec0378071009a098c2c18fe10c8207740df863f0bb21814028808e8143026c0d380268137000404d80a503320d741af88c9000e019403c80931d7600840509058814b00040358359033e01940cc80070002024c8a5807f01473144050c6db1ca63b14031409b80020254346809b208a00aa04dc00100321a34050809b00c90286121800481371a3400082ab0042026c1bf83e10bb21f8c03c409b84c6026c3468001229a316c86480788137000403581750d1a0c9406280a318e2026c83d8078813f027c05280a1014e360a056c19700c1028e03f80a300c902ae18a826f0bd60a6a053c0a5072e3632052c09f01420eac1ca8d8481430ebc1d68398813f06946c483b1073a388a04ec32b1d29026e16382631199025e38687370a7d00ce0aa81b108cd00060008032812b00044be40938002256a048c001170102360008c2081130004524407f8002265a03dc00117c101e600089a880ef000461f40718002302a037c001176501ae000894680cf0004594406580022462031c001134101860008ac480bf0004621405d800226da02bc585217501161958ffc8087192c3268226805700044c5897d058e25b2008c31d0a1a42d4033400d8ae6028c16a8f9c800b00040088003018e06840ca80051316251c498802b001a26da015c0010dae0112006c001065205ac4da8011128e25b400180c704b6256c0068d030bb216444be82c704420bba006c001136a25b44d4800d0bbe1eec832802a800b0e1c00081950342004400180c7000a340c46285d91342251c49889b5132e311402187bb0f22256a002c00100ae06540d0801112da251c49889b51352265c2ef8c450f76394c021800512b5010e00081a1136a06544988011128e265c62287bb0006031c36b89b720ca010a02bc0030159014638f90e8809300044c58947008b096c4ad4011833e000c063831b032a004402480450e1a39c434e8eda808b01240088003018e0c6c022805702c605840a480b702fe127c24e80510909015e0ca8003018e011418d848b02063b6c0bf816500a31794151404980220654073404582a601aa008c01107de000c06385910085004600180c70636134c30f8045002205840a480b702fe127c24287d91d39011600180c7008a187c26983ef032a06840a9806f091210bc85683dd00910136000909c809300044b6895b131626d4498897d13522684321816b058e098c2ef8ec50dd21bc438b86b7217e143c4cb40458c3e134c0aa84671e2a01c40084043800206540d08003018e25b44c589b5136e24c44be82fb1a3e00346838f48805700044b68043136900a6000895b136e24c481289a0801b00044b6800d136900462448fed020610ec0084003832a0004015800301ea0684498897d005200ac095800280731764808402f8c8241b43c285ce80570684000896d033e00bc00c802b000225f41838195017e24c2017c003005e1e3401c402f803200ac00080031f7206541838643132e24c44db816b005e251c2b9873d058a1eec3e08e530f8e1d247d789a1076e1cb47eb842f08ea26a48a084c30246102c1b2845e805f000c19f816d0636082c2f1802e8087210c4be4039898e1a7486681e5201e02e40fc803d082a222481d809507fd00be85381e5217214da015c001136a00bc01580e5032a000449888cb12f900be0ca8001005e2efc5508f87005500be00080e5181500ae0008003005600bc6218e9f00020bec7dc80bf17c100be0018001094226da015c001181612846064003834200044ad819f0002000c010802b128e00b6000825b131500ae09083170396213c3988661045d00a67c389b6804f00044da400b8002002a010c00112d9000e0ca8002801b3eb44d4400380060684003c0011261000e0d0800112b6001c001800d0342000401089b70dee2682010c0010c86236c004897c800f00340d080011352256c0008fad000e1eea00fc951130a260c4c3849106ce034c6d240198002262a00ac07d03d607f2006c001001a06844ad400d834200044da8001000624c40b5800d136e191479e8c470d1a0fbc2f88577128e00ec4be813f0c1e0b1c200400d800221e4005c25b128d001e72980059d8a2682001c19f000206844c54001800605bc00283450002003410580bb002a001c18a8cb118da14dc12a8cdd0af61562001c001000e001422480208003001c0028003003e002c02480190002258c195800b000a000c10587c7189a3ebc33589610c0a165c19f90650186095486f802b1245000600c800112e1006600c84930015007e188916e8033001c00f8027000a00040018039041600b427087730f8e00bc021833b0052428c00c4043801600b427087730f8e00bc62687750086412c30689728087002c0f3802f805a002c27087730f8e394c0018039000200bc0148be5190a0062017c4e10efa1ad400081b3131d) (ReplayFast.packedGroup 6 0x26440c8765005a42040bb400b808e022c00b40018c7e3d8c00d84b1095e004c0b980870c461814320804500160b440268469003a433c2848539006a077440a85bd04760844125824d0042083410b8099006e0004028825d0e161bd40608011074a0e446ea405180ae1a2c028405780ae25a2000c00106ce2452028c05100af0d9c000405192f2098c16382b50e421b74885400382c6000a01ac03700a20e3c1d28df91b8636dc6f58dd701f6016c01a405180a237f46e28db91c4e1efc6f64051872238b2001c43b00a2000a024c391071e390201bce0b006e012201cc045008200e40b1807480ab0e3c711405380520e6c1d28e0080a301147b180d4809b10cc02640298052383470183971c2500a6223838d0746389a001c0290005013e8b080028037006c001404d9d32000a025cc530005005600a8002809313f40014017802e000a022c4cd0005010e25c800280831a5c001403d8336000a01dc427000500e627a8002805f13cc0014027804e000e001802b810a00bc01540298876006a011c43307e614fc80490fd0086158c787401f87620e9c70f400d8052363a004c1ab0019001663c8d9e8003000400f8982800300ec4b2800105562662000c03912520004002891105fe00244ba8d1f1bb2176400186970c8100260008005122200e4494803b12ca002469e8041050e254a004c005122200e44948001127e07cc8794001800a24441a6803b12ca00e44948003133600241a18001133221344a989911d8a008c21f400993360014488800912e900ee01e80391252000c01d899b066e007c4c18697034224443e890610fed00ee01c892900060fa416881a112ea031c48882e900750026004803d80262662004c0030d0e18fc01c89290006213400f8175054a00f416c82e5001100f600f8983007224a4001884d12a61a1c26786750b46264412d8ec5127e1ba436e8c490132015c0ef403b8356260a00cc8ff003100e60cd8002806731e46cd40099322260c4a9891112ea3b1437486dd21e6260c7c589990c86312404c8057046a39a42bd89650c520024063402f81ee00bc2148fe11b961192017c0f71df607f2015c5831df6027a013c09f09e6009c015839d073e3902015cd871c6a0ec471640299b220e946bf40279b1e36441cd8d86804734f4374401f8356000a00cc6410c7e170c2e6817a8023377c6eb838f1ba1000633e80008017186439b4007833a00160d0800280030004001c005000e002c18b8003024200cc7634007800600140e28011004601ac02e809b004e006404a80050016000c799801f000e230c03f84c718de02e412d869d0125008e02e809b004e00641808095000a002c00f80071a3e00e432a401f832a002a001c00b0006031a002c0050015004e3278023009a1a340d4819b1f161a3c00f87850c8218fc2f8802f0052058c00980c70d2615dc2de401388d21a7c009802a80531a343278023009a18fc32085f1005e41ec01484e903423e2c3c2868f003e00ec34f803d0b7900ee3278023009a12f4346868f003e1a4c31185771d120b742b384af090e3cbc3ed402f8d62077a016c881125100a6346801f0b85008e01185770b021a3401d4023803e1a342de401f803e1a342e2864f0052013486285810aee149c2c480010d1a18e40118048805300a434684bd0c8219643c4863e8053034400fc5b50c9e007c02684271f161a3483c8f1f0be20dc401184b300523bec7958f2d001e00ae7ee81fa805311942a9906c803f3c7c2f880230b6a311c3469079218a128c014842708563e2c00b83710c7e181431380c70336039c034843f0096007c35e825b204a2502014c0010b6a311c00540238be20dda010c04f064100561ba915706e500360cf800c8023067c005400d834e002e006819900ca00340058011002a017400c82ff009a008401590951a16072c0558f7b01d60b8403985690a7e195c0f480230f750086032800d0016004400a805d0032013404a8029004208e417f8059013900a6032800d0016004400a805d009a025418a8019064a0bfc022834f0d82026439985691ce2008e3e38022802b19c40368182802300340a6802900160c741a085890d1a3a2424e8193212a00540084029804e00a4016805d00160034032801906560764010814d0682425c3e880791f5e19ac06586050b2e0afc02a802f0047008c049402f85d606ec058402d9ece0032014c1990019002e035800d00161cfc04981990059002e006800b01be0174006800b03320134032809500d600a4015865d018e16c4626402980ba00340cc8019009a0194195806b061202748a7882e80473dbc031400b801a024c0cc800a801b00bc0d6800d047600a2006c1ad004601fc032809306760d6c01386990d060034035400b80160062017c02300fe001c032802f035a028c40f806a805f008c03f800700ca024c36b86711f72031c03586a50129008e017868100460414049402380ca00bc2098027061a190c00380510042008c00c80631d8a1ba436e905900f2036c46d80c700120252011c333113e207c063806300d63b1410186e900461b7404a905911b601e2028c02f0d0202040d6402f805e06b4014c69920c200a2017c1ad089200bc02e9077000d00be0d6833b000e017419b8065012a45bc16e802f1ca61f1c0c3903f190a04d406480c71ed2)) (q (ReplayFast.packedGroup 3 0x16f2007c0410096001c007801119963a72007c00f20b60dd2008c0070002012c008804e800f012c00380e1004e012c0d18007800201040034011808218fc1c584651b9607fa006c041007e00343bf8640801b00341b680410031003601f80e106ea17dc02086408017002c1c4882a801731740188c5680133ad42e14007801a007c72083a91c31001601480050756014a002c005072a0e84702400580aa383a001c037009238d41d28e2c8003012c2c8807d0106058c0b28007007a00240158015007200bc31f8003004a3d8c00086410c7e188c0ed82150c0a011401b80110016025c0628005071e00ca008ceb105a2) (ReplayFast.packedGroup 2 0x402080030c7e155401340038082001401d8641000600fc7ca4003800a00043db8041000500160008041000e003400282c30c7d001e02080010012027a000c0450082004c003804308660004007845d08ca002c2f485f70c7e1a4c31190010046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28126 : (runProg 6 (evenMask 217) (s28126,get4 s28126 0) p28126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h36 h46 h47 h60 h64 h76 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u92 := (R u124 (R u84 (R u76 Z1459 76) 84) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s28126 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4027 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1042,Z5118,Z1042,Z1042⟩,⟨Z1976,Z5736,Z1976,Z1976⟩,⟨Z2991,Z7733,Z2991,Z2991⟩⟩,⟨⟨(R u84 Z179 84),Z4395,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1322,Z5240,Z1322,Z1322⟩,⟨Z2232,Z6082,Z2232,Z2232⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R u1 Z421 1),Z4729,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1504 29),Z5459,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2502 49),(R Z6544 u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3501⟩,⟨⟨Z724,(R Z4848 u8 8),Z724,Z724⟩,⟨Z1811,Z5579,Z1811,Z1811⟩,⟨(R u120 Z2771 120),Z6848,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4167,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,Z5142,Z1102,Z1102⟩,⟨Z2032,Z5809,Z2032,Z2032⟩,⟨(R u124 Z3032 124),(R Z7769 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z265,Z4487,Z265,Z265⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨(R u109 Z2315 109),Z6198,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3320⟩,⟨⟨(R u76 Z497 76),(R Z4770 u8 8),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1552,Z5493,Z1552,Z1552⟩,⟨(R u49 Z2523 49),(R Z6580 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3574⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4878 u8 8) u103 103),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u36 Z1829 36),Z5623,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2810 u56 56),(R (R Z7021 u64 64) u108 108),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4223 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1154 24),Z5176,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2136,Z5862,Z2136,Z2136⟩,⟨(R u124 (R (R (R Z3104 u92 92) u108 108) u116 116) 124),(R (R (R Z7822 u64 64) u108 108) u116 116),(R u124 (R (R (R Z3104 u92 92) u108 108) u116 116) 124),(R u124 (R (R (R Z3104 u92 92) u108 108) u116 116) 124)⟩⟩,⟨⟨Z295,Z4547,Z295,Z295⟩,⟨(R Z1410 u92 92),Z5298,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2361 109),Z6366,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3375⟩,⟨⟨(R Z533 u12 12),(R (R Z4805 u8 8) u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1591 93),Z5521,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),Z6614,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3652⟩,⟨⟨Z900,Z5061,Z900,Z900⟩,⟨Z1894,Z5661,Z1894,Z1894⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7363 u108 108),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4336,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,Z5220,Z1254,Z1254⟩,⟨(R Z2185 u108 108),Z6010,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3208⟩,⟨⟨Z347,(R Z4647 u103 103),Z347,Z347⟩,⟨(R u93 Z1488 93),Z5434,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z6430,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3455⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4826 u8 8),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5553,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2708 113),(R Z6656 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3719⟩,⟨⟨(R Z959 u20 20),Z5096,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1949 u46 46),Z5700,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2967 u60 60),(R (R Z7551 u64 64) u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩,(R Z3991 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4043 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1065,Z5125,Z1065,Z1065⟩,⟨Z1984,Z5742,Z1984,Z1984⟩,⟨Z3012,Z7737,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z195 1),Z4416,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1329,Z5246,Z1329,Z1329⟩,⟨(R Z2238 u108 108),Z6114,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u120 Z3299 120)⟩,⟨⟨Z455,(R Z4754 u8 8),Z455,Z455⟩,⟨(R u29 Z1508 29),Z5474,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z6552,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3545⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4853 u8 8),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1815 u100 100),(R Z5590 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2775 120),(R Z6856 u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4187,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1111 24),(R Z5157 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u120 Z2072 120),(R Z5818 u103 103),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3037,(R Z7777 u108 108),Z3037,Z3037⟩⟩,⟨⟨Z277,Z4519,Z277,Z277⟩,⟨Z1364,Z5278,Z1364,Z1364⟩,⟨(R u109 Z2319 109),(R Z6210 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3325⟩,⟨⟨(R u76 Z501 76),(R Z4775 u8 8),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1556 29),Z5501,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2527 49),Z6588,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3589⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4884 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u36 Z1834 36),(R Z5627 u103 103),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u120 Z2820 120),(R (R Z7157 u64 64) u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4231,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,Z5185,Z1167,Z1167⟩,⟨Z2151,Z5962,Z2151,Z2151⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z300,Z4595,Z300,Z300⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5312,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2365 109),(R Z6378 u116 116),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3390⟩,⟨⟨(R u76 Z542 76),(R Z4811 u8 8),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1595 93),Z5527,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2588 49),(R (R Z6630 u108 108) u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3675⟩,⟨⟨(R Z907 u20 20),Z5066,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1920 u103 103),Z5675,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2902 49),Z7493,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4343,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1278,Z5224,Z1278,Z1278⟩,⟨Z2189,(R Z6027 u64 64),Z2189,Z2189⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z351 u103 103),Z4656,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1492 93),Z5441,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2470 80),(R Z6496 u92 92),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3462⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4831 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u36 Z1725 36),(R Z5559 u103 103),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2734,(R (R Z6672 u64 64) u116 116),Z2734,Z2734⟩,Z3737⟩,⟨⟨(R u84 Z969 84),Z5102,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1960,Z5718,Z1960,Z1960⟩,⟨(R u124 Z2975 124),(R Z7598 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R Z3996 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4123,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R Z5130 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1996,(R Z5790 u103 103),Z1996,Z1996⟩,⟨(R Z3020 u60 60),(R Z7747 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4441,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1342,Z5252,Z1342,Z1342⟩,⟨(R u36 Z2244 36),Z6138,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u124 Z3303 124)⟩,⟨⟨Z478,(R Z4759 u8 8),Z478,Z478⟩,⟨(R u93 Z1528 93),(R Z5481 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),(R Z6566 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3555⟩,⟨⟨(R u80 Z759 80),(R (R Z4868 u8 8) u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u36 Z1821 36),(R Z5600 u103 103),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2779,(R (R Z6873 u64 64) u116 116),Z2779,Z2779⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4197,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1143 u88 88),Z5163,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5827 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3044,(R Z7783 u116 116),Z3044,Z3044⟩⟩,⟨⟨Z285,(R Z4524 u103 103),Z285,Z285⟩,⟨Z1376,(R Z5285 u103 103),Z1376,Z1376⟩,⟨(R u109 Z2323 109),Z6238,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3335⟩,⟨⟨Z505,(R Z4779 u8 8),Z505,Z505⟩,⟨(R u29 Z1566 29),Z5510,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2553 113),(R Z6599 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4892 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u36 Z1838 36),Z5637,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2839 u103 103),(R Z7250 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4251,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1196 u88 88),Z5209,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2158 u46 46),Z5994,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z318,Z4615,Z318,Z318⟩,⟨(R u29 Z1475 29),(R Z5423 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2412 109),(R Z6398 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3422⟩,⟨⟨(R u76 Z546 76),(R Z4815 u8 8),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5534 u103 103),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2613 113),(R Z6638 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3684⟩,⟨⟨(R u84 Z923 84),Z5072,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1928,(R Z5681 u103 103),Z1928,Z1928⟩,⟨(R u113 Z2933 113),(R Z7525 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4367,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),Z5229,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,(R Z6059 u92 92),Z2198,Z2198⟩,Z3259⟩,⟨⟨(R u80 Z388 80),Z4675,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1496 93),Z5447,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2477 80),(R Z6514 u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3467⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4837 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1759 u100 100),(R Z5565 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2752,(R Z6711 u64 64),Z2752,Z2752⟩,Z3756⟩,⟨⟨Z980,(R Z5107 u103 103),Z980,Z980⟩,⟨Z1967,Z5724,Z1967,Z1967⟩,⟨(R u124 Z2983 124),(R Z7688 u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩,(R Z4003 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4143,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1096 24),Z5137,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z2002 u47 47),Z5797,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u124 Z3028 124),(R (R Z7753 u64 64) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z247,Z4452,Z247,Z247⟩,⟨(R Z1354 u92 92),Z5259,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2307 45),Z6150,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨(R u76 Z489 76),(R Z4763 u8 8),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1533 93),(R Z5487 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2518 113),Z6572,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3566⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4874 u8 8),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u36 Z1825 36),Z5607,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2801,(R Z7002 u108 108),Z2801,Z2801⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4207,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1147 u88 88),(R Z5167 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2121 109),Z5842,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R (R Z3100 u92 92) u116 116) 124),(R (R Z7797 u108 108) u116 116),(R u124 (R (R Z3100 u92 92) u116 116) 124),(R u124 (R (R Z3100 u92 92) u116 116) 124)⟩⟩,⟨⟨Z291,Z4531,Z291,Z291⟩,⟨Z1406,(R Z5291 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2356 109),Z6274,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3352⟩,⟨⟨Z525,(R Z4800 u8 8),Z525,Z525⟩,⟨(R u93 Z1580 93),Z5515,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),(R Z6606 u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4903 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1879 45),Z5654,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 Z2880 120),(R (R Z7272 u108 108) u116 116),(R u120 Z2880 120),(R u120 Z2880 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4324,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1200,(R Z5214 u103 103),Z1200,Z1200⟩,⟨Z2180,(R Z6003 u108 108),Z2180,Z2180⟩,Z3202⟩,⟨⟨Z329,(R Z4631 u103 103),Z329,Z329⟩,⟨(R u93 Z1484 93),Z5429,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2433 u103 103),Z6418,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3430⟩,⟨⟨Z551,(R Z4820 u8 8),Z551,Z551⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5540,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3710⟩,⟨⟨Z927,Z5091,Z927,Z927⟩,⟨Z1940,Z5691,Z1940,Z1940⟩,⟨Z2946,(R Z7539 u108 108),Z2946,Z2946⟩,(R Z3979 u8 8)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4380,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1310,Z5235,Z1310,Z1310⟩,⟨(R Z2211 u47 47),(R Z6074 u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z402 u88 88),Z4703,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1500,Z5455,Z1500,Z1500⟩,⟨(R u49 Z2494 49),Z6536,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3493⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4842 u8 8),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1763,Z5571,Z1763,Z1763⟩,⟨(R u120 Z2763 120),Z6840,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3762⟩,⟨⟨(R (R (R (R u84 Z1037 84) u88 88) u92 92) u116 116),Z5113,(R (R (R (R u84 Z1037 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1037 84) u88 88) u92 92) u116 116)⟩,⟨Z1972,(R Z5730 u103 103),Z1972,Z1972⟩,⟨(R u124 Z2987 124),(R (R Z7699 u92 92) u116 116),(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R (R Z4019 u8 8) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4031 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1044 29),(R Z5119 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1980,Z5737,Z1980,Z1980⟩,⟨Z2997,(R Z7734 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4403,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1323,Z5241,Z1323,Z1323⟩,⟨Z2235,Z6086,Z2235,Z2235⟩,(R u124 Z3296 124)⟩,⟨⟨(R u65 Z440 65),Z4731,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1505 29),Z5462,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2504 49),(R Z6546 u116 116),(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3503⟩,⟨⟨Z741,(R Z4850 u8 8),Z741,Z741⟩,⟨(R (R Z1812 u100 100) u103 103),Z5580,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u120 Z2772 120),(R Z6849 u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4171,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z5143,Z1105,Z1105⟩,⟨(R u36 Z2035 36),Z5810,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u124 Z3033 124),(R Z7770 u116 116),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z267,Z4491,Z267,Z267⟩,⟨(R Z1359 u92 92),Z5266,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2316 109),Z6200,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3321⟩,⟨⟨(R u76 Z498 76),(R Z4771 u8 8),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1553,Z5494,Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z6582,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩,⟨⟨(R u80 Z818 80),(R (R Z4881 u8 8) u103 103),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u36 Z1830 36),Z5624,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u120 Z2815 120),(R (R Z7026 u64 64) u116 116),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4224 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1155 24),Z5177,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2139,Z5868,Z2139,Z2139⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7826 u64 64) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z296,Z4551,Z296,Z296⟩,⟨(R Z1411 u92 92),Z5301,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2362 109),Z6368,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3378⟩,⟨⟨(R Z536 u12 12),(R Z4806 u8 8),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1592 93),(R Z5524 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),Z6620,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3665⟩,⟨⟨Z901,Z5062,Z901,Z901⟩,⟨(R u109 Z1905 109),Z5662,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R Z7364 u116 116),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4338 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),Z5221,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2186 u108 108),Z6014,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3209⟩,⟨⟨(R Z348 u103 103),Z4651,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1489 93),(R Z5435 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6434,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3456⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4827 u8 8),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5554,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2713 113),(R Z6658 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3724⟩,⟨⟨(R Z960 u20 20),Z5097,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1950 u46 46),Z5701,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2968 u60 60),Z7588,(R Z2968 u60 60),(R Z2968 u60 60)⟩,(R Z3992 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4047 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1070 93),Z5126,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1987,Z5745,Z1987,Z1987⟩,⟨Z3016,(R Z7740 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u1 Z201 1),Z4427,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1330,Z5249,Z1330,Z1330⟩,⟨(R Z2239 u108 108),Z6118,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3300⟩,⟨⟨Z459,(R Z4755 u8 8),Z459,Z459⟩,⟨(R u29 Z1509 29),Z5475,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6554,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3546⟩,⟨⟨(R Z750 u47 47),(R Z4854 u8 8),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1817 u103 103),Z5591,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2776 120),(R Z6857 u116 116),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4194,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5158,Z1114,Z1114⟩,⟨(R u120 Z2076 120),(R Z5821 u103 103),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3038,(R Z7778 u108 108),Z3038,Z3038⟩⟩,⟨⟨Z281,Z4520,Z281,Z281⟩,⟨Z1368,Z5280,Z1368,Z1368⟩,⟨(R u109 Z2320 109),(R Z6212 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3326⟩,⟨⟨Z502,(R (R Z4776 u8 8) u103 103),Z502,Z502⟩,⟨(R u29 Z1557 29),Z5502,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),Z6592,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3591⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4887 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u36 Z1835 36),(R Z5630 u103 103),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u120 Z2822 120),Z7207,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4235,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1192,Z5186,Z1192,Z1192⟩,⟨Z2152,Z5974,Z2152,Z2152⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z314,Z4599,Z314,Z314⟩,⟨(R u29 Z1468 29),Z5418,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2381,(R Z6380 u116 116),Z2381,Z2381⟩,Z3413⟩,⟨⟨(R u76 Z543 76),(R Z4812 u8 8),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1604,Z5530,Z1604,Z1604⟩,⟨(R u49 Z2590 49),(R (R Z6632 u108 108) u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3677⟩,⟨⟨(R u84 Z920 84),Z5067,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1924,Z5678,Z1924,Z1924⟩,⟨(R u49 Z2907 49),(R Z7514 u92 92),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4350,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),Z5226,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2192,Z6030,Z2192,Z2192⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z352 u103 103),Z4667,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1493 93),Z5442,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2471 80),(R Z6500 u92 92),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3463⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4832 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1737,(R Z5560 u103 103),Z1737,Z1737⟩,⟨Z2742,Z6674,Z2742,Z2742⟩,Z3738⟩,⟨⟨(R u84 Z970 84),Z5103,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1962,Z5719,Z1962,Z1962⟩,⟨(R u124 Z2976 124),(R Z7599 u116 116),(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R Z3997 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),Z5131,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1998 u47 47),(R Z5791 u103 103),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z3021 u60 60),(R (R Z7748 u108 108) u116 116),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4443,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1350,Z5253,Z1350,Z1350⟩,⟨(R u36 Z2247 36),(R Z6142 u108 108),(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u120 Z3304 120)⟩,⟨⟨(R Z483 u12 12),(R (R Z4760 u8 8) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1530 93),(R Z5482 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2514 113),(R Z6567 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3559⟩,⟨⟨Z776,(R Z4869 u8 8),Z776,Z776⟩,⟨(R u36 Z1822 36),Z5601,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2780,Z6992,Z2780,Z2780⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4199,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1144 u88 88),Z5164,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5831 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3051,(R Z7784 u116 116),Z3051,Z3051⟩⟩,⟨⟨Z286,Z4525,Z286,Z286⟩,⟨Z1381,(R Z5286 u103 103),Z1381,Z1381⟩,⟨(R u109 Z2324 109),Z6257,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3337⟩,⟨⟨Z510,(R Z4782 u8 8),Z510,Z510⟩,⟨(R u29 Z1567 29),Z5512,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2554 113),(R Z6600 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4893 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u36 Z1840 36),Z5645,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u120 Z2868 120),(R Z7251 u116 116),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4314,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1197 u88 88),Z5210,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2159 u46 46),Z5996,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z3180 u64 64)⟩,⟨⟨Z320,Z4619,Z320,Z320⟩,⟨(R u29 Z1476 29),Z5424,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2420 109),Z6410,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3424⟩,⟨⟨(R u76 Z547 76),(R Z4817 u8 8),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1659,Z5535,Z1659,Z1659⟩,⟨(R u113 Z2614 113),(R Z6643 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3688⟩,⟨⟨(R u84 Z924 84),Z5088,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1934,(R Z5682 u103 103),Z1934,Z1934⟩,⟨(R u113 Z2934 113),Z7531,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3914⟩⟩,⟨⟨⟨Z139,Z4368,Z139,Z139⟩,⟨(R u93 Z1293 93),Z5230,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,Z6062,Z2199,Z2199⟩,Z3260⟩,⟨⟨(R u80 Z390 80),Z4676,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1497 93),Z5449,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2481 80),(R Z6524 u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3488⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4838 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1760 u100 100),Z5566,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2754,(R Z6730 u64 64),Z2754,Z2754⟩,Z3758⟩,⟨⟨Z988,Z5108,Z988,Z988⟩,⟨Z1968,(R Z5725 u103 103),Z1968,Z1968⟩,⟨(R u124 Z2984 124),(R (R Z7690 u92 92) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R Z4007 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4159 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1098 24),Z5139,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z2003 u47 47),Z5800,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u124 Z3029 124),(R Z7754 u116 116),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z255,Z4463,Z255,Z255⟩,⟨(R Z1355 u92 92),(R Z5260 u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z6154,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,Z3317⟩,⟨⟨Z491,(R Z4766 u8 8),Z491,Z491⟩,⟨(R u93 Z1534 93),Z5488,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),(R Z6574 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3568⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4875 u8 8),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u36 Z1826 36),Z5618,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2802,(R Z7003 u116 116),Z2802,Z2802⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4211,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,(R Z5170 u103 103),Z1148,Z1148⟩,⟨(R u109 Z2122 109),Z5846,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z7802 u64 64) u108 108),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z292,Z4535,Z292,Z292⟩,⟨(R Z1407 u92 92),Z5293,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2357 109),Z6280,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3353⟩,⟨⟨Z529,(R Z4801 u8 8),Z529,Z529⟩,⟨(R u93 Z1581 93),Z5516,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),(R Z6608 u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5058,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1880 45),(R Z5655 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 (R Z2887 u116 116) 120),Z7312,(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4325,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1203 24),Z5215,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2182,(R Z6004 u108 108),Z2182,Z2182⟩,Z3205⟩,⟨⟨Z332,(R Z4632 u103 103),Z332,Z332⟩,⟨(R u93 Z1485 93),Z5430,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R Z6424 u108 108),Z2435,Z2435⟩,Z3451⟩,⟨⟨Z555,(R Z4821 u8 8),Z555,Z555⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5541,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z6651 u64 64) u108 108),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3713⟩,⟨⟨Z934,Z5093,Z934,Z934⟩,⟨Z1943,Z5692,Z1943,Z1943⟩,⟨Z2952,(R Z7540 u116 116),Z2952,Z2952⟩,(R Z3983 u8 8)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4386,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1311,Z5236,Z1311,Z1311⟩,⟨(R Z2212 u47 47),(R Z6076 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u1 Z408 1),Z4704,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),(R Z5456 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2497 49),Z6538,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3495⟩,⟨⟨(R Z696 u46 46),(R Z4843 u8 8),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1765,Z5572,Z1765,Z1765⟩,⟨(R u120 Z2764 120),(R Z6841 u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3763⟩,⟨⟨(R (R (R u84 Z1038 84) u88 88) u116 116),Z5114,(R (R (R u84 Z1038 84) u88 88) u116 116),(R (R (R u84 Z1038 84) u88 88) u116 116)⟩,⟨Z1973,(R Z5731 u103 103),Z1973,Z1973⟩,⟨(R u124 Z2988 124),(R (R Z7704 u64 64) u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R (R Z4020 u8 8) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4032 u8 8),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u29 Z1050 29),Z5120,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1981,Z5738,Z1981,Z1981⟩,⟨Z2999,(R Z7735 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4413,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1327,Z5242,Z1327,Z1327⟩,⟨(R Z2236 u108 108),(R Z6098 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u65 Z447 65),(R Z4751 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1506 29),Z5463,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),(R Z6548 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3506⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z4851 u8 8) u103 103),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5586,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u120 Z2773 120),(R Z6850 u116 116),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4172,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1107 24),Z5146,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u36 Z2041 36),Z5816,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u124 Z3034 124),(R Z7775 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4495,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1360,Z5267,Z1360,Z1360⟩,⟨(R u109 Z2317 109),(R Z6206 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3323⟩,⟨⟨(R u76 Z499 76),(R Z4772 u8 8),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1554 29),Z5497,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),Z6584,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3581⟩,⟨⟨(R u80 Z819 80),(R (R Z4882 u8 8) u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u36 Z1832 36),(R Z5625 u103 103),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u120 Z2817 120),(R Z7130 u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4227,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1158 24),Z5181,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2146,Z5954,Z2146,Z2146⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7829 u64 64) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z297,Z4552,Z297,Z297⟩,⟨Z1412,Z5305,Z1412,Z1412⟩,⟨(R u109 Z2363 109),(R Z6374 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3382⟩,⟨⟨(R u76 Z539 76),(R Z4807 u8 8),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1593 93),Z5525,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),(R Z6625 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3668⟩,⟨⟨(R Z905 u20 20),Z5064,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u109 Z1906 109),(R Z5672 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R (R Z7377 u108 108) u116 116),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4340 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1260 29),Z5222,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2187,Z6020,Z2187,Z2187⟩,Z3211⟩,⟨⟨(R Z349 u103 103),Z4652,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1490 93),Z5436,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6447 u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3458⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4829 u8 8),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1712,Z5557,Z1712,Z1712⟩,⟨(R u113 Z2719 113),(R Z6660 u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3733⟩,⟨⟨(R u84 Z967 84),Z5100,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1956,Z5707,Z1956,Z1956⟩,⟨(R Z2970 u60 60),(R Z7590 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R Z3994 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4048 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),Z5127,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1990,Z5746,Z1990,Z1990⟩,⟨Z3017,(R Z7741 u108 108),Z3017,Z3017⟩⟩,⟨⟨(R u1 Z207 1),Z4428,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1332,(R Z5250 u103 103),Z1332,Z1332⟩,⟨(R Z2240 u108 108),Z6130,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨Z466,(R Z4756 u8 8),Z466,Z466⟩,⟨(R u29 Z1510 29),Z5476,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2509 113),Z6556,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3547⟩,⟨⟨(R u80 Z755 80),(R Z4857 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u36 Z1819 36),Z5596,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2777,(R (R Z6863 u108 108) u116 116),Z2777,Z2777⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4195,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,Z5159,Z1140,Z1140⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5823 u103 103),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3042,(R (R Z7781 u64 64) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z282,(R Z4521 u103 103),Z282,Z282⟩,⟨Z1369,Z5283,Z1369,Z1369⟩,⟨(R u109 Z2321 109),Z6218,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3331⟩,⟨⟨Z503,(R Z4777 u8 8),Z503,Z503⟩,⟨(R u29 Z1564 29),Z5508,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z6596,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3595⟩,⟨⟨(R u80 Z827 80),(R Z4888 u8 8),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u36 Z1836 36),(R Z5631 u103 103),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2828,(R Z7208 u108 108),Z2828,Z2828⟩,Z3854⟩⟩,⟨⟨⟨Z88,Z4236,Z88,Z88⟩,⟨Z1193,Z5192,Z1193,Z1193⟩,⟨Z2156,Z5990,Z2156,Z2156⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z315,Z4602,Z315,Z315⟩,⟨(R u29 Z1471 29),Z5419,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2409 109),Z6382,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3417⟩,⟨⟨(R u76 Z544 76),(R Z4813 u8 8),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1606,Z5531,Z1606,Z1606⟩,⟨(R u49 Z2591 49),(R Z6634 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3680⟩,⟨⟨(R u84 Z921 84),Z5068,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1925,Z5679,Z1925,Z1925⟩,⟨(R u113 Z2921 113),Z7522,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4351,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),(R Z5227 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2193,Z6046,Z2193,Z2193⟩,(R Z3237 u47 47)⟩,⟨⟨(R u80 Z384 80),Z4669,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1494 93),Z5443,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2475,(R (R Z6508 u92 92) u108 108),Z2475,Z2475⟩,Z3464⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4833 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1755,(R Z5561 u103 103),Z1755,Z1755⟩,⟨Z2743,Z6680,Z2743,Z2743⟩,Z3739⟩,⟨⟨(R u84 Z971 84),Z5104,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1963,Z5720,Z1963,Z1963⟩,⟨Z2978,(R (R Z7612 u108 108) u116 116),Z2978,Z2978⟩,(R Z3999 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4135,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1088 93),Z5132,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1999 u47 47),(R Z5795 u103 103),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R Z3023 u60 60),(R Z7749 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4447,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1351,Z5256,Z1351,Z1351⟩,⟨(R u36 Z2253 36),(R Z6146 u116 116),(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u76 Z486 76),(R Z4761 u8 8),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1531 93),(R Z5483 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),(R Z6568 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3563⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4870 u8 8),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u36 Z1823 36),Z5603,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2785,(R Z6994 u108 108),Z2785,Z2785⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4203,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1145 u88 88),(R Z5165 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2115 109),Z5838,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3079 124),(R (R Z7786 u64 64) u116 116),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z289,Z4527,Z289,Z289⟩,⟨Z1382,(R Z5287 u103 103),Z1382,Z1382⟩,⟨(R u109 Z2326 109),Z6260,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3339⟩,⟨⟨Z512,(R Z4783 u8 8),Z512,Z512⟩,⟨(R u29 Z1568 29),(R Z5513 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2555 113),(R Z6602 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4896 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1871,Z5646,Z1871,Z1871⟩,⟨(R u120 Z2869 120),(R Z7258 u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4316,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1198 u88 88),Z5211,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2161 u46 46),Z5998,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z321 u8 8),(R Z4623 u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1477 29),Z5425,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2421 109),Z6414,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3427⟩,⟨⟨(R u76 Z548 76),(R (R Z4818 u8 8) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5536,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2615 113),(R Z6644 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3707⟩,⟨⟨(R u84 Z925 84),Z5089,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1936,(R Z5686 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2939 113),(R Z7532 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3922⟩⟩,⟨⟨⟨Z141,Z4369,Z141,Z141⟩,⟨Z1304,Z5233,Z1304,Z1304⟩,⟨Z2205,Z6066,Z2205,Z2205⟩,Z3261⟩,⟨⟨(R u80 Z394 80),Z4687,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1498 93),Z5452,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2482 u108 108),(R (R Z6531 u64 64) u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3489⟩,⟨⟨Z671,(R Z4840 u8 8),Z671,Z671⟩,⟨(R Z1761 u100 100),Z5567,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2757 u56 56),Z6798,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3759⟩,⟨⟨(R u84 Z1018 84),Z5109,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1969,(R Z5726 u103 103),Z1969,Z1969⟩,⟨(R u124 Z2985 124),(R (R Z7691 u92 92) u116 116),(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R Z4015 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4163,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1099 24),(R Z5140 u103 103),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2030,Z5801,Z2030,Z2030⟩,⟨(R u124 Z3030 124),(R Z7755 u116 116),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z256,Z4467,Z256,Z256⟩,⟨(R Z1356 u92 92),Z5261,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2313 109),Z6156,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3318⟩,⟨⟨Z495,(R Z4767 u8 8),Z495,Z495⟩,⟨(R u93 Z1535 93),Z5489,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2520 113),(R Z6576 u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3569⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z4876 u8 8) u103 103),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u36 Z1827 36),Z5619,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2804,(R Z7008 u64 64),Z2804,Z2804⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4219,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1149 24),(R Z5171 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2128 109),Z5852,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124),(R (R Z7818 u108 108) u116 116),(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124)⟩⟩,⟨⟨Z293,Z4536,Z293,Z293⟩,⟨(R Z1408 u92 92),Z5296,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2358 109),Z6350,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3357⟩,⟨⟨Z530,(R Z4802 u8 8),Z530,Z530⟩,⟨(R u93 Z1583 93),Z5519,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2575,Z6610,Z2575,Z2575⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5059,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1885 45),Z5656,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),Z7353,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4328,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z5216,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R Z2183 u108 108),(R Z6006 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3206⟩,⟨⟨Z340,(R Z4641 u103 103),Z340,Z340⟩,⟨(R u93 Z1486 93),Z5431,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R Z6426 u116 116),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,Z3452⟩,⟨⟨Z557,(R Z4824 u8 8),Z557,Z557⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5551 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2682 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3715⟩,⟨⟨Z936,(R Z5094 u103 103),Z936,Z936⟩,⟨(R Z1945 u46 46),Z5693,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2963,Z7544,Z2963,Z2963⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z4388,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1317,Z5238,Z1317,Z1317⟩,⟨(R Z2215 u47 47),(R Z6078 u116 116),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3293⟩,⟨⟨(R u1 Z414 1),Z4707,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1502 29),Z5457,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2500 49),Z6540,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3498⟩,⟨⟨(R u80 Z708 80),(R Z4844 u8 8),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u36 Z1770 36),Z5575,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2768,(R Z6842 u116 116),Z2768,Z2768⟩,Z3764⟩,⟨⟨(R (R (R (R u84 Z1040 84) u88 88) u92 92) u116 116),Z5115,(R (R (R (R u84 Z1040 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1040 84) u88 88) u92 92) u116 116)⟩,⟨Z1974,Z5732,Z1974,Z1974⟩,⟨Z2989,(R (R (R Z7712 u92 92) u108 108) u116 116),Z2989,Z2989⟩,(R Z4023 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4041 u8 8),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u29 Z1051 29),Z5121,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1983,Z5741,Z1983,Z1983⟩,⟨Z3011,Z7736,Z3011,Z3011⟩⟩,⟨⟨Z194,Z4415,Z194,Z194⟩,⟨Z1328,Z5245,Z1328,Z1328⟩,⟨(R Z2237 u108 108),(R Z6099 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u65 Z452 65),(R Z4753 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1507 29),(R Z5473 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z6550,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3519⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4852 u8 8),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5589,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2774 120),(R Z6855 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3773⟩⟩,⟨⟨⟨Z35,Z4183,Z35,Z35⟩,⟨(R u24 Z1108 24),Z5147,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u120 Z2070 120),(R Z5817 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z3035 124),(R (R Z7776 u108 108) u116 116),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z276,Z4507,Z276,Z276⟩,⟨Z1363,(R Z5277 u103 103),Z1363,Z1363⟩,⟨(R u109 Z2318 109),(R Z6208 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3324⟩,⟨⟨(R u76 Z500 76),(R Z4773 u8 8),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1555 29),Z5498,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),Z6586,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3582⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4883 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u36 Z1833 36),(R Z5626 u103 103),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u120 Z2818 120),(R (R Z7152 u108 108) u116 116),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4228,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1164,Z5182,Z1164,Z1164⟩,⟨Z2150,Z5958,Z2150,Z2150⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z299,(R Z4592 u103 103),Z299,Z299⟩,⟨Z1414,Z5306,Z1414,Z1414⟩,⟨(R u109 Z2364 109),(R Z6376 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3385⟩,⟨⟨(R u76 Z541 76),(R Z4808 u8 8),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1594 93),Z5526,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2587 49),(R Z6626 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3672⟩,⟨⟨(R Z906 u20 20),(R Z5065 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 Z1917 109),Z5673,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2895 49),(R (R Z7382 u64 64) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4341,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1261 29),Z5223,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2188 u108 108),(R Z6026 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z350 u103 103),Z4655,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1491 93),Z5438,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2469,(R Z6448 u64 64),Z2469,Z2469⟩,Z3460⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4830 u8 8) u103 103),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u36 Z1723 36),Z5558,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2731,(R Z6668 u116 116),Z2731,Z2731⟩,Z3735⟩,⟨⟨(R u84 Z968 84),Z5101,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1957,(R Z5717 u103 103),Z1957,Z1957⟩,⟨(R u124 Z2973 124),(R Z7591 u116 116),(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R Z3995 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4121,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),Z5129,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1993,Z5752,Z1993,Z1993⟩,⟨Z3018,(R Z7742 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z213 1),(R Z4440 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,Z5251,Z1341,Z1341⟩,⟨Z2243,Z6134,Z2243,Z2243⟩,(R u124 Z3302 124)⟩,⟨⟨Z477,(R Z4757 u8 8),Z477,Z477⟩,⟨(R u93 Z1527 93),Z5479,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z6560,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3550⟩,⟨⟨(R u80 Z757 80),(R Z4858 u8 8),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u36 Z1820 36),Z5599,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2778,(R (R Z6868 u64 64) u108 108),Z2778,Z2778⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4196,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1142 u88 88),Z5160,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2083,(R Z5826 u103 103),Z2083,Z2083⟩,⟨Z3043,(R Z7782 u116 116),Z3043,Z3043⟩⟩,⟨⟨Z283,(R Z4523 u103 103),Z283,Z283⟩,⟨Z1370,Z5284,Z1370,Z1370⟩,⟨(R u109 Z2322 109),(R Z6231 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3333⟩,⟨⟨Z504,(R Z4778 u8 8),Z504,Z504⟩,⟨(R u29 Z1565 29),Z5509,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),(R Z6598 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4889 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u36 Z1837 36),Z5636,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2831,Z7248,Z2831,Z2831⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4247,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1195 u88 88),Z5208,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2157 u46 46),Z5992,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3158⟩,⟨⟨Z317,Z4604,Z317,Z317⟩,⟨(R u29 Z1472 29),Z5420,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2411 109),Z6386,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3418⟩,⟨⟨(R u76 Z545 76),(R Z4814 u8 8),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5533,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),(R Z6636 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3682⟩,⟨⟨(R u84 Z922 84),Z5071,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1927,(R Z5680 u103 103),Z1927,Z1927⟩,⟨(R u113 Z2928 113),(R Z7524 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4352,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1287 93),Z5228,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2197,Z6050,Z2197,Z2197⟩,Z3258⟩,⟨⟨Z386,Z4671,Z386,Z386⟩,⟨(R u93 Z1495 93),(R Z5446 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2476 80),(R (R Z6512 u92 92) u116 116),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4836 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1756,(R Z5564 u103 103),Z1756,Z1756⟩,⟨Z2751,Z6692,Z2751,Z2751⟩,Z3741⟩,⟨⟨Z979,Z5106,Z979,Z979⟩,⟨Z1966,Z5723,Z1966,Z1966⟩,⟨Z2979,(R (R Z7617 u64 64) u108 108),Z2979,Z2979⟩,(R Z4000 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4136,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,Z5136,Z1095,Z1095⟩,⟨(R Z2001 u47 47),Z5796,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u124 Z3026 124),(R Z7750 u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z244,Z4451,Z244,Z244⟩,⟨Z1353,Z5257,Z1353,Z1353⟩,⟨(R u45 Z2306 45),(R Z6148 u116 116),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨(R u76 Z488 76),(R Z4762 u8 8),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1532 93),(R Z5486 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2516 113),Z6570,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3564⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4871 u8 8),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u36 Z1824 36),Z5606,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2787,(R Z6995 u116 116),Z2787,Z2787⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4204,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1146,(R Z5166 u103 103),Z1146,Z1146⟩,⟨(R u109 Z2116 109),Z5841,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R (R Z3099 u108 108) u116 116) 124),(R Z7793 u64 64),(R u124 (R (R Z3099 u108 108) u116 116) 124),(R u124 (R (R Z3099 u108 108) u116 116) 124)⟩⟩,⟨⟨Z290,Z4528,Z290,Z290⟩,⟨Z1383,(R Z5290 u103 103),Z1383,Z1383⟩,⟨(R u109 Z2328 109),(R Z6272 u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3351⟩,⟨⟨Z524,(R Z4799 u8 8),Z524,Z524⟩,⟨(R u29 Z1569 29),Z5514,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2556 113),(R Z6604 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4897 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1873 45),Z5652,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2874 120),(R Z7259 u116 116),(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4317,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),Z5213,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2171,(R Z6002 u108 108),Z2171,Z2171⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z323 u8 8),(R Z4627 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1483 29),Z5426,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2424 109),Z6416,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3428⟩,⟨⟨Z550,(R Z4819 u8 8),Z550,Z550⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5537,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6648 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3708⟩,⟨⟨Z926,Z5090,Z926,Z926⟩,⟨Z1937,Z5687,Z1937,Z1937⟩,⟨Z2942,(R Z7533 u116 116),Z2942,Z2942⟩,(R Z3942 u103 103)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4377,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1307,Z5234,Z1307,Z1307⟩,⟨(R Z2210 u47 47),Z6070,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3263⟩,⟨⟨(R u80 Z397 80),Z4691,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1499 93),Z5453,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2493 49),Z6534,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3491⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z4841 u8 8) u103 103),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1762 u100 100),Z5570,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2762 120),Z6839,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3761⟩,⟨⟨(R (R (R u84 Z1036 84) u88 88) u92 92),Z5110,(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨Z1971,(R Z5727 u103 103),Z1971,Z1971⟩,⟨(R u124 Z2986 124),(R (R Z7698 u92 92) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4164,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,Z5141,Z1101,Z1101⟩,⟨(R u36 Z2031 36),Z5802,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u124 Z3031 124),(R (R Z7758 u64 64) u116 116),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z264,Z4472,Z264,Z264⟩,⟨(R Z1357 u92 92),Z5262,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2314 109),(R Z6166 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3319⟩,⟨⟨(R u76 Z496 76),(R Z4769 u8 8),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1536 93),Z5492,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2521 113),(R Z6578 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3572⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4877 u8 8) u103 103),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u36 Z1828 36),Z5620,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2807,(R (R Z7016 u108 108) u116 116),Z2807,Z2807⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4220,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1152 24),Z5172,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2133,Z5855,Z2133,Z2133⟩,⟨(R u124 (R (R (R Z3103 u92 92) u108 108) u116 116) 124),(R (R Z7819 u108 108) u116 116),(R u124 (R (R (R Z3103 u92 92) u108 108) u116 116) 124),(R u124 (R (R (R Z3103 u92 92) u108 108) u116 116) 124)⟩⟩,⟨⟨Z294,Z4545,Z294,Z294⟩,⟨(R Z1409 u92 92),Z5297,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2360 109),Z6362,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3372⟩,⟨⟨Z531,(R Z4804 u8 8),Z531,Z531⟩,⟨(R u93 Z1590 93),Z5520,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2576 49),Z6611,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3639⟩,⟨⟨Z883,Z5060,Z883,Z883⟩,⟨(R u45 Z1886 45),Z5658,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R Z7356 u116 116),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4334,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),Z5217,(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R Z2184 u108 108),(R Z6008 u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3207⟩,⟨⟨Z343,(R Z4643 u103 103),Z343,Z343⟩,⟨(R u93 Z1487 93),Z5432,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R Z6428 u116 116),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,Z3454⟩,⟨⟨Z564,(R Z4825 u8 8),Z564,Z564⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5552,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2693 49),(R Z6654 u116 116),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3716⟩,⟨⟨(R Z957 u20 20),Z5095,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1946 u46 46),Z5696,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2965,(R (R Z7546 u108 108) u116 116),Z2965,Z2965⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4392 u103 103),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1321,(R Z5239 u103 103),Z1321,Z1321⟩,⟨Z2229,(R Z6080 u116 116),Z2229,Z2229⟩,Z3294⟩,⟨⟨(R u1 Z420 1),Z4708,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1503 29),Z5458,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2501 49),(R Z6542 u108 108),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3500⟩,⟨⟨Z722,(R Z4847 u8 8),Z722,Z722⟩,⟨(R u36 Z1772 36),Z5576,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2770,(R Z6847 u64 64),Z2770,Z2770⟩,Z3765⟩,⟨⟨(R (R (R (R u84 Z1041 84) u88 88) u92 92) u116 116),Z5116,(R (R (R (R u84 Z1041 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1041 84) u88 88) u92 92) u116 116)⟩,⟨Z1975,Z5733,Z1975,Z1975⟩,⟨Z2990,(R (R (R Z7717 u64 64) u92 92) u108 108),Z2990,Z2990⟩,(R Z4024 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28126 ok28126)
