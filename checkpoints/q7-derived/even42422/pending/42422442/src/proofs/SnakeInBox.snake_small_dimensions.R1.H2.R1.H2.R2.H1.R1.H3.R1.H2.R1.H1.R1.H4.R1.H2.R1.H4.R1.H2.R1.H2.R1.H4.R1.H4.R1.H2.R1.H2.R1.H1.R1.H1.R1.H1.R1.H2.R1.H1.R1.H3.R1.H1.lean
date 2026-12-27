import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s28540 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 57349) (lf 57349)) (node (lf 11611185285) (lf 105565196386356) (lf 11611185285) (lf 11611185285)) (node (lf 1459221260487139332) (lf 10402529328) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16040927463) (lf 134151425392676) (lf 16040927463) (lf 16040927463))) (node (node (lf 1122439) (lf 8855139796094808195088) (lf 1122439) (lf 1122439)) (node (lf 1062952877763674276) (lf 138552693194836) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906611341) (lf 138005219033168) (lf 15906611341) (lf 15906611341)) (node (lf 131407344877742) (lf 7969876235535350530084) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206178758790) (lf 94568469331996) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447573) (lf 1130493675953225742) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 1071931485487235080) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 972886377069412422) (lf 2056427) (lf 2056427))) (node (node (lf 12282159239) (lf 138549069316126) (lf 12282159239) (lf 12282159239)) (node (lf 1466539) (lf 16845684774) (lf 1466539) (lf 1466539)) (node (lf 778271) (lf 9530114062) (lf 778271) (lf 778271)) (lf 3408159))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 12282290311) (lf 8855301946572114755638) (lf 12282290311) (lf 12282290311)) (node (lf 1035945575462789254) (lf 1130512370469748792) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1621357445551800392) (lf 16375513136) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 9597722763) (lf 7084333429808762830864) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 1130494775062216712) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 1130537662727225452) (lf 16309199059) (lf 16309199059)) (node (lf 141303419347177) (lf 1107976775717748774) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79724123619464) (lf 7822284264148849655836) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508531) (lf 1098963530759962638) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101272279) (lf 8707754990291166740488) (lf 15101272279) (lf 15101272279)) (node (lf 141303419248833) (lf 1108004263508508752) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 14563844233) (lf 9297978762848117375020) (lf 14563844233) (lf 14563844233)) (node (lf 8389107757) (lf 16846323828) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668572) (lf 1062927584633421838) (lf 140752589668572) (lf 140752589668572)) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3277173) (lf 13221798021) (lf 13221798021)) (node (lf 101166211170440) (lf 116561118134336) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333745221) (lf 1130522266879852612) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930667) (lf 17181474884) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731940491) (lf 8855301925681393827856) (lf 9731940491) (lf 9731940491)) (node (lf 62125695688721) (lf 1130537656016338952) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311307415701) (lf 8707502788712033533960) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329300533) (lf 17180524592) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 29139004465157) (lf 6420241643651337650206) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076626847213796245654) (lf 1130522263658627092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 9076842994153359736840) (lf 1827019) (lf 1827019)) (node (lf 3416479) (lf 1153052362060709992) (lf 3416479) (lf 3416479))) (node (node (lf 1269899) (lf 117659287601196) (lf 1269899) (lf 1269899)) (node (lf 532543) (lf 1130531060825522212) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 1062930883168305172) (lf 7315726437) (lf 7315726437)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 1053937981860438154) (lf 138551887888456) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107668906121) (lf 1130531063107223622) (lf 128107668906121) (lf 128107668906121)) (node (lf 16980484325) (lf 127557845188696) (lf 16980484325) (lf 16980484325))) (node (node (lf 25840603750411) (lf 138548129792016) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308953267) (lf 137998105182220) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 130851011411976) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 1062950674377605176) (lf 2023543) (lf 2023543))) (node (node (lf 117110136348821) (lf 8855301933377975222302) (lf 117110136348821) (lf 117110136348821)) (node (lf 1581241) (lf 1130512368188047382) (lf 1581241) (lf 1581241)) (node (lf 15101305045) (lf 135249326424076) (lf 15101305045) (lf 15101305045)) (lf 3457297)) (node (node (lf 86441664369572064459407374) (lf 109962840309806) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702584) (lf 1130522264866586662) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 882787995705966614) (lf 15906676901) (lf 15906676901)) (lf 3342661)))) (node (node (node (node (lf 1161938600137375748) (lf 3391835) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 99517413499013) (lf 8855337974269622157364) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295801989) (lf 138004279394352) (lf 14295801989) (lf 14295801989)) (node (lf 16577847527) (lf 11140726822) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731907717) (lf 7084261372214724771856) (lf 9731907717) (lf 9731907717)) (node (lf 1433647) (lf 131956428636256) (lf 1433647) (lf 1433647)) (node (lf 129757137682572) (lf 1130533263338471512) (lf 129757137682572) (lf 129757137682572)) (node (lf 62129856946225) (lf 8707908128071660404772) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 44531361898509) (lf 95667980976156) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915996881045) (lf 882790748645785614) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 7305739390291907379208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088509751603462204) (lf 1098987168514834502) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 118209782145171) (lf 95669054717996) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 13154607172) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 134149948997646) (lf 1843297) (lf 1843297)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 127005338427527) (lf 131953610063926) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933166964805) (lf 1130522266074546232) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257865) (lf 12348686392) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624270987) (lf 95667175669776) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 1130504670667014152) (lf 131404458745999) (lf 131404458745999)) (node (lf 16309182611) (lf 1130538762373087342) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 107757508788272) (lf 1990771) (lf 1990771))) (node (node (lf 9731932296) (lf 9298059818845317169180) (lf 9731932296) (lf 9731932296)) (node (lf 65424767508503) (lf 738675560972320788) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564368585) (lf 1153030365385375752) (lf 14564368585) (lf 14564368585)) (node (lf 1157563658807279808) (lf 1071986461069115472) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 118757323341960) (lf 105564659515436) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953559197) (lf 2097307) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 140747018469390) (lf 876645) (lf 876645)) (lf 3457327))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 127555698213000) (lf 138551351017536) (lf 127555698213000) (lf 127555698213000)) (node (lf 48933703852041) (lf 1071964473856475204) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792429613) (lf 129755660517446) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 86321394720901) (lf 8855337954478412857360) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446929) (lf 698139315498287116) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002018649834406084) (lf 6124994647185017716744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576181) (lf 140753058463792) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537312403) (lf 8855211861385427648542) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 1130537656821645332) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 1153056753664835592) (lf 2056403) (lf 2056403)) (lf 3178761)) (node (node (lf 10478164998020038606860) (lf 138550008840236) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 1130537657895387172) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 10066722838) (lf 7852630117) (lf 7852630117)) (lf 3522875))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416811) (lf 138551887888456) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044953874296258696) (lf 1130537660177088582) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1957999) (lf 130857453863016) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365067) (lf 7822131141761518780444) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638579221) (lf 1130531059214909452) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038389123694614) (lf 7305649318299359805448) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798647) (lf 891820483728162884) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650327059) (lf 7822320294045380313118) (lf 30238650327059) (lf 30238650327059)) (node (lf 516139) (lf 1130522263792844822) (lf 516139) (lf 516139)) (node (lf 1810645) (lf 1098955282677366796) (lf 1810645) (lf 1810645)) (lf 3277077)) (node (node (lf 999903581552459926) (lf 131953073193006) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197728441) (lf 1071947981182058534) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 1107967979624726550) (lf 1892455) (lf 1892455)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 1324087980348203014) (lf 1474612) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1468220762355195910) (lf 134150821412912) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577781927) (lf 12348489776) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187977) (lf 6420241635954756255760) (lf 1187977) (lf 1187977)) (node (lf 61026184060967) (lf 1130480481410842632) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750363153) (lf 1130538760896692312) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 1107976775717486630) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175837705) (lf 8855247889082935050268) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857885867424759972) (lf 85221681266702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348809) (lf 7969876220142187741192) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445872513899808129212) (lf 8707836089169320017990) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7896026205551422750854) (lf 98967589650476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575925) (lf 1269840) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 8781397854696597929998) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (node (lf 15637733541) (lf 8855401025763917086774) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874311) (lf 1130537659237564472) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 135252279214136) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 24740957888523) (lf 8855247882485865283600) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 85221278613512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 76974940848136) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 1044943972181000240) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422740499) (lf 138548935098396) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 85222083657748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761883) (lf 1071931485487497224) (lf 761883) (lf 761883)) (node (lf 3195139) (lf 140753461166160) (lf 3195139) (lf 3195139))) (node (node (lf 118759605043336) (lf 8855337969871575646252) (lf 118759605043336) (lf 118759605043336)) (node (lf 16980091061) (lf 828752501791981604) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 108861583835156) (lf 1892581) (lf 1892581)) (lf 3309873))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 3020251147) (lf 117660629778496) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147973) (lf 1107993270875504708) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484331) (lf 17181491270) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246853) (lf 131951059927056) (lf 10537246853) (lf 10537246853)) (node (lf 3691421747) (lf 1130493675819008012) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 9127198728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 1108019656671526960) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283283) (lf 95668115193886) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639157) (lf 747682760361295894) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956932425629850) (lf 9395634188) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326217)) (node (node (lf 990878240020267148) (lf 100067235512366) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575599) (lf 137999849750566) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 127553416003606) (lf 7852564517) (lf 7852564517)) (lf 3473729))) (node (node (node (lf 1188959098322862084) (lf 6346382602065745772560) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 59926672416781) (lf 138552693194836) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925323) (lf 138003205521488) (lf 1925323) (lf 1925323)) (node (lf 13503521126143666995246) (lf 135255768875116) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 96217938927759) (lf 6420241642551826022428) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864357) (lf 1130537656284774412) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441649815) (lf 747672310303211528) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805928259798) (lf 972885277557784644) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47832447049751) (lf 1294366) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548467) (lf 1071941933532561430) (lf 1548467) (lf 1548467)) (node (lf 1810589) (lf 666610815545278478) (lf 1810589) (lf 1810589)) (lf 3277079)) (node (node (lf 29140078338053) (lf 116559910174766) (lf 29140078338053) (lf 29140078338053)) (node (lf 140750441922748) (lf 1107976778201088038) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274535) (lf 101166076067876) (lf 7047274535) (lf 7047274535)) (lf 3293515)))) (node (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 131953475846196) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118210990497927) (lf 138005219033136) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 14496235568) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1138699) (lf 7822194185559232315408) (lf 1138699) (lf 1138699)) (node (lf 61026049777679) (lf 16845438984) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271053890756624) (lf 1130537662458789992) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 13577312605488510795824) (lf 972868784883367974) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10035389090457605750796) (lf 7822239228152575868956) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9002857885867424645268) (lf 1130531059349127182) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509781) (lf 1153029265873731592) (lf 123709622509781) (lf 123709622509781)) (node (lf 1720439936224313406) (lf 1044953867785797712) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 12416376969) (lf 7084369473998944649260) (lf 12416376969) (lf 12416376969)) (node (lf 4094074925) (lf 16846225512) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474265) (lf 8781478919489890746382) (lf 141302345474265) (lf 141302345474265)) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 131953610063926) (lf 12416491657) (lf 12416491657)) (node (lf 57729259986953) (lf 1130512371275055172) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 127556503011396) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887652990688889487364) (lf 100065222246416) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189365777) (lf 1130533257969762312) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400632852) (lf 78074452492296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 129749620490288) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 9298122869240100470812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1130511268542185492) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 8560262102494514708488) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 9076870059731589120088) (lf 3293443) (lf 3293443))) (node (node (lf 221203) (lf 1409068) (lf 221203) (lf 221203)) (node (lf 1564735) (lf 1130512369127571492) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 134150351650836) (lf 1990887) (lf 1990887)) (lf 3408183))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 138551351017536) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 138001997496390) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057823917) (lf 15972810832) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 9298113855443775946768) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 1130511268005314572) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254355) (lf 9127460872) (lf 65426915254355) (lf 65426915254355)) (node (lf 1135041812513849524) (lf 882806687403638840) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12147925125) (lf 100066161770526) (lf 12147925125) (lf 12147925125)) (node (lf 1515703) (lf 1130504671606538262) (lf 1515703) (lf 1515703)) (node (lf 6510321693) (lf 118756651761676) (lf 6510321693) (lf 6510321693)) (lf 3326221)) (node (node (lf 10551816850382935736334) (lf 105564793733166) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 891803996086911014) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 747680006884605974) (lf 15638241477) (lf 15638241477)) (lf 3178821))) (node (node (node (lf 1188989885118226436) (lf 7084252365015470014480) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 90673421238059478307651596) (lf 2064508) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13624713357) (lf 130852286480464) (lf 13624713357) (lf 13624713357)) (node (lf 1080995317913796782) (lf 17181868148) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 711647915559436422) (lf 7379472334386467536924) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337364) (lf 1130485979371716622) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 891787497708060680) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805122822326) (lf 1098986069003206724) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14429642899) (lf 117658348077086) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 1130538756467507222) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 91268994875406) (lf 794719) (lf 794719)) (lf 3440925)) (node (node (lf 1315106069726666756) (lf 138550143057966) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1459221260487163973) (lf 107762541953072) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 7986798663) (lf 118758262374436) (lf 7986798663) (lf 7986798663)) (lf 3244369))))) (node (node (node (node (node (lf 90117) (lf 3178841) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 105565196386356) (lf 15369347237) (lf 15369347237)) (node (lf 14295834821) (lf 16844980272) (lf 14295834821) (lf 14295834821)) (node (lf 16577798375) (lf 135250937036836) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004103) (lf 85771570872336) (lf 13490004103) (lf 13490004103)) (node (lf 1062944631225090188) (lf 123159664394326) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129757137682628) (lf 17181925456) (lf 129757137682628) (lf 129757137682628)) (node (lf 1974385) (lf 8560172045895129923620) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 9297933718055750565916) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 747682759824424974) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 1098953083654111240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 1044943972181082182) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 6715398563727063498796) (lf 14429642887) (lf 14429642887)) (node (lf 1466523) (lf 1269808) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 118756785979406) (lf 15101321431) (lf 15101321431)) (lf 3473695))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 15503646887) (lf 105565330604086) (lf 15503646887) (lf 15503646887)) (node (lf 126458200121478) (lf 101165472284728) (lf 126458200121478) (lf 126458200121478)) (node (lf 1621357445551784008) (lf 16509747248) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 11476770955) (lf 7379481334988652527632) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 85221278351368) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916691) (lf 1099009161364930670) (lf 14295916691) (lf 14295916691)) (node (lf 132507124990184) (lf 891813885987192880) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 79724123619464) (lf 105563585773596) (lf 79724123619464) (lf 79724123619464)) (node (lf 34638441930791) (lf 1107970730014720014) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 8781541966586139164680) (lf 14564384969) (lf 14564384969)) (node (lf 141304157569248) (lf 1062977062656868432) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 14564139157) (lf 105564659515436) (lf 14564139157) (lf 14564139157)) (node (lf 8389107741) (lf 16509747227) (lf 8389107741) (lf 8389107741)) (node (lf 140752589668568) (lf 1071934784022380558) (lf 140752589668568) (lf 140752589668568)) (lf 3375405))) (node (node (node (lf 7231862348606289805445) (lf 3342709) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127555698213028) (lf 123158187999296) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933166948361) (lf 1044942876092203076) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792478765) (lf 13288210502) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95118293049483) (lf 105562780467216) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416605713) (lf 1130538755527983112) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704738771093) (lf 8781289765007005958152) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 1108004263508508720) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46731190509573) (lf 7084324430306089467934) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651826838) (lf 1130533258775068692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 8781713103371979554824) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 9076897090125446414440) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 123156845821996) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 1130533259848810532) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 1107966880113098772) (lf 7852597349) (lf 7852597349)) (lf 3391803))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 116561655005256) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258756) (lf 1130533262130511942) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906676909) (lf 130856380121176) (lf 15906676909) (lf 15906676909))) (node (node (lf 25840603750407) (lf 6715326497336932417564) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308920467) (lf 972862741059141644) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003799) (lf 134149546344456) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986896983) (lf 1071957873766563896) (lf 7986896983) (lf 7986896983))) (node (node (lf 117110136283269) (lf 105563719991326) (lf 117110136283269) (lf 117110136283269)) (node (lf 516157) (lf 85222218137622) (lf 516157) (lf 516157)) (node (lf 1843421) (lf 738667307924226060) (lf 1843421) (lf 1843421)) (lf 3522833)) (node (node (lf 122606218043535) (lf 109962840309806) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441187619047702576) (lf 1044926383417786406) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 891795194960723990) (lf 16443547845) (lf 16443547845)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404100) (lf 138004547862576) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040911047) (lf 130853024677926) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499205) (lf 7379409277394614468624) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189349415) (lf 138553498501216) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970471896088716) (lf 1071975468972752984) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129856913489) (lf 9076843009546522525732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 26939175854089) (lf 6715425576528734748700) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702859460773) (lf 1130511268139532302) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777753) (lf 828737103596027912) (lf 1777753) (lf 1777753)) (node (lf 141304224719085) (lf 1107994367903793222) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100615985488007) (lf 7822203208151649861676) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 16845930564) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600517712) (lf 135249460641806) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3260777) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 1490998) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259987013) (lf 1130531062167699512) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145189) (lf 127555697705016) (lf 16175145189) (lf 16175145189))) (node (node (lf 7453250302387237781643) (lf 9297942718657935556624) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 882790748243132424) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089988771796639890) (lf 1130538762775740532) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7986913395) (lf 1071964470836232240) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (node (lf 65424633258007) (lf 1130493676355878932) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101272265) (lf 972852292208951304) (lf 15101272265) (lf 15101272265)) (node (lf 141303352131776) (lf 1099008059235991632) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118759605059732) (lf 9298023798844391161900) (lf 118759605059732) (lf 118759605059732)) (node (lf 16980123837) (lf 2097403) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 8781695092272004923406) (lf 876647) (lf 876647)) (lf 3178801))) (node (node (node (lf 2617319431) (lf 3277175) (lf 2617319431) (lf 2617319431)) (node (lf 127555698196616) (lf 116561118134336) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729796874249) (lf 1130534361507938372) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429734148749317144620) (lf 130855172161606) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731940485) (lf 109960827043856) (lf 9731940485) (lf 9731940485)) (node (lf 11216124835161333678124) (lf 698140415009931276) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8117540287063797563540) (lf 7305586267904576503816) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706483601589) (lf 1071986461069115440) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12147925139) (lf 94568603549726) (lf 12147925139) (lf 12147925139)) (node (lf 171527639580724) (lf 1130538756333289492) (lf 171527639580724) (lf 171527639580724)) (node (lf 1728667) (lf 78074720927756) (lf 1728667) (lf 1728667)) (lf 3211529)) (node (node (lf 85837127663780156267462668) (lf 98967723868206) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 1107975678689460260) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 108861718052886) (lf 7315693637) (lf 7315693637)) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964941) (lf 117661971955796) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044953874296242312) (lf 1107994370387132486) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584210991) (lf 134155988795496) (lf 7584210991) (lf 7584210991))) (node (node (lf 96216999387275) (lf 7895918118056491204636) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987412517) (lf 1071941932861472780) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 7969732104954111623176) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 8707755023276515573828) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836371475) (lf 109961766567966) (lf 47830836371475) (lf 47830836371475)) (node (lf 417835) (lf 1044920335768289302) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 8707691942095406694412) (lf 16980353237) (lf 16980353237)) (lf 3326229)) (node (node (lf 999903581552459918) (lf 1425454) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304824) (lf 1130534359494672422) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 9076843001849941131286) (lf 7449944167) (lf 7449944167)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 1324114369164197927) (lf 116560312827956) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1468229558448218118) (lf 138005084799024) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15503777959) (lf 13153894448) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490069641) (lf 7084324422609508073488) (lf 13490069641) (lf 13490069641)) (node (lf 61026184060943) (lf 698136016694919176) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843385361) (lf 1130533264412213352) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695729) (lf 828753596270444582) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361882121) (lf 98966515908636) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424759956) (lf 137998239399950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 8560172030501967134728) (lf 53332287332425) (lf 53332287332425)) (node (lf 9335178535360133824700) (lf 8781623065464292442182) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10134659209) (lf 8855247897879028072492) (lf 10134659209) (lf 10134659209)) (node (lf 4362575917) (lf 2056272) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457315920) (lf 1071934784022118414) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326245))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 12416508041) (lf 117659958689846) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453641) (lf 1130538758749208632) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 108864805060676) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957921293) (lf 98965710602256) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 137997836746760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 8707493781512778776584) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 1107994367903711280) (lf 16443662515) (lf 16443662515))) (node (node (lf 82814444134824463330082835) (lf 116558702215196) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730988573316399126) (lf 137998641790996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765570287955020955674) (lf 1098953083654373384) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3219847) (lf 1108019656671526992) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 109962706092076) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 1130504672546062372) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 9932767252) (lf 1925349) (lf 1925349)) (lf 3195187))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 7181017131) (lf 9298122889031309770816) (lf 7181017131) (lf 7181017131)) (node (lf 110514274869385) (lf 1130538759554515012) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 14496235600) (lf 15906726061) (lf 15906726061))) (node (node (lf 11610988677) (lf 1179664) (lf 11610988677) (lf 11610988677)) (node (lf 3557187603) (lf 747682759690207244) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834291348) (lf 101164197019656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134705544077493) (lf 140753863868464) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10537312389) (lf 7379508364282998194206) (lf 10537312389) (lf 10537312389)) (node (lf 12416639157) (lf 1130494776001740822) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 101164465455116) (lf 1810525) (lf 1810525)) (lf 3178765)) (node (node (lf 990895282651873428) (lf 7896026214343152943150) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575583) (lf 1130504672680280102) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 135249997512726) (lf 6778560549) (lf 6778560549)) (lf 3506497))) (node (node (node (lf 9740205138888510980100) (lf 6420169578360718196752) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403915789) (lf 1753174) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 127553751547984) (lf 1663115) (lf 1663115)) (node (lf 132507192090799) (lf 135255903092846) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938911371) (lf 6641602571436743295004) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864341) (lf 1107970729880502284) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415255) (lf 7969741112153366380552) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928259766) (lf 1044942872669454404) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10256777044238822162438) (lf 138549069316126) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548459) (lf 1130534358420930582) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 8781316789903305113614) (lf 16980353181) (lf 16980353181)) (lf 3326231)) (node (node (lf 55528894341157) (lf 117659421818926) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441922744) (lf 1130538757541249062) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986864231) (lf 107763145932836) (lf 7986864231) (lf 7986864231)) (lf 3342667)))) (node (node (node (node (lf 872488965) (lf 3195235) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 138550545711156) (lf 12282355879) (lf 12282355879)) (node (lf 126458200129735) (lf 882806692436803640) (lf 126458200129735) (lf 126458200129735)) (node (lf 1621357445551800420) (lf 15570108464) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1006739467) (lf 8855211853688846254096) (lf 1006739467) (lf 1006739467)) (node (lf 91276186993368266130636814) (lf 738675560167014408) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1728595) (lf 1108013062084804712) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 1062940778772955174) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389090457605734408) (lf 100066027552796) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1499191) (lf 1130533258372415502) (lf 1499191) (lf 1499191)) (node (lf 119311441764553) (lf 891787498379329544) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304224686305) (lf 1062968266563715152) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 14563860617) (lf 100067101294636) (lf 14563860617) (lf 14563860617)) (node (lf 4094074909) (lf 15838961772) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942040) (lf 882783597659455502) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260711))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 15637880997) (lf 138550679928886) (lf 15637880997) (lf 15637880997)) (node (lf 48933703852101) (lf 107762542051396) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943787) (lf 129755526299716) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997286160605194) (lf 9297978747454954586128) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 62125695688749) (lf 1071941932593037320) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307530437) (lf 6124958618387998687240) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 130849266335792) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 891797948303196180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 8707836055084459556872) (lf 2056413) (lf 2056413)) (node (lf 3326211) (lf 1153055659521900632) (lf 3326211) (lf 3326211))) (node (node (lf 1286299) (lf 138550008840236) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 972867689868099620) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 135249863294996) (lf 1990891) (lf 1990891)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 117661166649416) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 972886381565771846) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980517101) (lf 16375513168) (lf 16980517101) (lf 16980517101))) (node (node (lf 17043571204107) (lf 117657408552976) (lf 17043571204107) (lf 17043571204107)) (node (lf 12148170899) (lf 891797947766325260) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 118756383326216) (lf 48934106587159) (lf 48934106587159)) (node (lf 1103514964915290292) (lf 891813886658396216) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14295408773) (lf 9297978755151535980574) (lf 14295408773) (lf 14295408773)) (node (lf 12953526453) (lf 882790749182656534) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 127552744914956) (lf 8389369941) (lf 8389369941)) (lf 3162383)) (node (node (lf 10551960965571011592206) (lf 7822284274044454305838) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 1130512369261789222) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 82468741185558) (lf 15638241445) (lf 15638241445)) (lf 3195205))) (node (node (node (lf 9731907719) (lf 7379400270195359711248) (lf 9731907719) (lf 9731907719)) (node (lf 130304812884133) (lf 117661971955796) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906611397) (lf 138004682096720) (lf 15906611397) (lf 15906611397)) (node (lf 1080995317913796782) (lf 17181884534) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783705509597364358) (lf 94568469331996) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025196665124454420) (lf 10403037198) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 74772159791112) (lf 122609976533143) (lf 122609976533143)) (node (lf 1112522164304265398) (lf 140750642348100) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10671546503) (lf 123155906297886) (lf 10671546503) (lf 10671546503)) (node (lf 1564843) (lf 11007123492) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 9529851918) (lf 6510338079) (lf 6510338079)) (lf 3490077)) (node (node (lf 1315106070263537668) (lf 7379517383576880857140) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1459212463588810756) (lf 138001863180336) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 7986798631) (lf 127554355527716) (lf 7986798631) (lf 7986798631)) (lf 3391829))))) (node (node (node (node (node (lf 90119) (lf 3277145) (lf 90119) (lf 90119)) (node (lf 12148056197) (lf 109963242962996) (lf 12148056197) (lf 12148056197)) (node (lf 13490495621) (lf 138003205521456) (lf 13490495621) (lf 13490495621)) (node (lf 15638257863) (lf 17181212708) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490004103) (lf 6346391609265000529936) (lf 13490004103) (lf 13490004103)) (node (lf 1062952877763674252) (lf 131955757547606) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 120959836651660) (lf 1044953871208480856) (lf 120959836651660) (lf 120959836651660)) (node (lf 62129856946281) (lf 7969885242734605287460) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 7084333436405832597532) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 85221681004558) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 1107960283043069960) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585662906428) (lf 1062958370958999622) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 14429905047) (lf 7084333445201925619756) (lf 14429905047) (lf 14429905047)) (node (lf 2056371) (lf 2056240) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 127552879132686) (lf 15101321375) (lf 15101321375)) (lf 3490079))) (node (node (node (lf 2483134469) (lf 3424615) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 9298023804341949300790) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 138001057972280) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 2097200) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624254603) (lf 95667175669776) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 137997836484616) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309215443) (lf 1130537662861443182) (lf 16309215443) (lf 16309215443)) (node (lf 140753663541484) (lf 101160438923312) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731948684) (lf 9298023790048298139676) (lf 9731948684) (lf 9731948684)) (node (lf 31339772698647) (lf 1130485979774369812) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622493385) (lf 9002902895471056437256) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304157569216) (lf 1071984262045827152) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 14564139145) (lf 7822284272944942678060) (lf 14564139145) (lf 14564139145)) (node (lf 12953559221) (lf 16510050422) (lf 12953559221) (lf 12953559221)) (node (lf 140752589652184) (lf 1098956382189256718) (lf 140752589652184) (lf 140752589652184)) (lf 3391789))) (node (node (node (lf 1105927) (lf 3162487) (lf 1105927) (lf 1105927)) (node (lf 127554490237064) (lf 131954281152576) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729259970569) (lf 1130531062973005892) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930661) (lf 118760544075846) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10537246859) (lf 9298023783451228373008) (lf 10537246859) (lf 10537246859)) (node (lf 62126769446957) (lf 140747891343368) (lf 62126769446957) (lf 62126769446957)) (node (lf 134705007206597) (lf 81372987424776) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724904574675183108148) (lf 1062977062656868400) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801187861) (lf 7379472335485979164702) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1071941933398343700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 9003074032256896827400) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 1153052362329145452) (lf 3514795) (lf 3514795))) (node (node (lf 10478020865789331144716) (lf 131952938975276) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 1071946881670430756) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 9076843000750429503508) (lf 7047258181) (lf 7047258181)) (lf 3473723))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131685) (lf 117661166649416) (lf 26941055131685) (lf 26941055131685)) (node (lf 972888033719779464) (lf 1071965573368102982) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16980484269) (lf 135254426697816) (lf 16980484269) (lf 16980484269))) (node (node (lf 81604190059559036492267526) (lf 7084261378811794538524) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1482805) (lf 1130522263121756172) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 135249057988616) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896951) (lf 1098979471933440056) (lf 7986896951) (lf 7986896951))) (node (node (lf 7822230220957683957892) (lf 9298023791147809767454) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499763) (lf 137998776270870) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 6789140486433576091660) (lf 16980386013) (lf 16980386013)) (lf 3490067)) (node (node (lf 855771350710796430) (lf 116559910174766) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047669808) (lf 1130531060959739942) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547813) (lf 972859988790345750) (lf 16443547813) (lf 16443547813)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 1026919682631049348) (lf 117659824472116) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630279) (lf 130852286480432) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 135251071254566) (lf 16040911015) (lf 16040911015))) (node (node (lf 1122437) (lf 86871082516496) (lf 1122437) (lf 1122437)) (node (lf 61026184060971) (lf 138554572243056) (lf 61026184060971) (lf 61026184060971)) (node (lf 129757137633420) (lf 1130534362850115672) (lf 129757137633420) (lf 129757137633420)) (node (lf 62129856913457) (lf 1153049058962374692) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44531361898505) (lf 7379508363183486566428) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322458773) (lf 891797947900542990) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348821) (lf 9076626821371245559816) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513900345131228) (lf 140750776565830) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118208171532423) (lf 8855220876281263800364) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 13288824902) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12986944728738600517712) (lf 17181032462) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 116560447045686) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 1071957876786708536) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 129754720993336) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 7379508356586416799760) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 891797947497889800) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 140753998102555) (lf 1744981) (lf 1744981)) (node (lf 7986896947) (lf 108857020432432) (lf 7986896947) (lf 7986896947))) (node (node (lf 1543675923) (lf 131951865233436) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 747682760227078164) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008925627905638600) (lf 1044909887320621064) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1157563658807279808) (lf 140753326932048) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 972878684649324680) (lf 109962706092076) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12685058221) (lf 747687708499165220) (lf 12685058221) (lf 12685058221)) (node (lf 942183) (lf 9076870019049658892302) (lf 942183) (lf 942183)) (lf 3211569))) (node (node (node (lf 4764803079) (lf 3342711) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 9298113881832055013440) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 1098986071620747332) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175177963) (lf 134153707094086) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537279629) (lf 9298059812248247402512) (lf 10537279629) (lf 10537279629)) (node (lf 11216124826914795126800) (lf 10403020812) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834406036) (lf 8707538817509052563464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 1108016358136594480) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295408787) (lf 7084333437505344225310) (lf 14295408787) (lf 14295408787)) (node (lf 171528109367348) (lf 16845553686) (lf 171528109367348) (lf 171528109367348)) (node (lf 2056395) (lf 81373255860236) (lf 2056395) (lf 2056395)) (lf 3227913)) (node (node (lf 103914386137229) (lf 7084369475098456277038) (lf 103914386137229) (lf 103914386137229)) (node (lf 516127) (lf 1130538757407031332) (lf 516127) (lf 516127)) (node (lf 7315693605) (lf 10066984982) (lf 7315693605) (lf 7315693605)) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 131955623329876) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1130538759688732742) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 135255500439656) (lf 7449960495) (lf 7449960495))) (node (node (lf 87420906365063) (lf 86871887822876) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987412501) (lf 1130534357749841932) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748119) (lf 8707601867903835865096) (lf 119311441748119) (lf 119311441748119)) (node (lf 13798700558169410289718) (lf 9002902928456405270596) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 30238650327047) (lf 9298059819944828796958) (lf 30238650327047) (lf 30238650327047)) (node (lf 11584834534455200006170) (lf 1130531059885998102) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14832803997) (lf 1098955282677628940) (lf 14832803997) (lf 14832803997)) (lf 3162391)) (node (node (lf 8191210140077751713934) (lf 138550143057966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151800) (lf 1098969578946330662) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 91270471270436) (lf 7986815079) (lf 7986815079)) (lf 3195211)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 1324114368627269638) (lf 117659824472116) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12027736550504451858438) (lf 135247849455643) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9076870068535266164902) (lf 13288128560) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13490069641) (lf 7379472327789397770256) (lf 13490069641) (lf 13490069641)) (node (lf 25841409253391) (lf 698139315229851656) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192721) (lf 1071984265065775208) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722499121) (lf 882796791798988838) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398541) (lf 7084369465202851627036) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002839869819446395028) (lf 1130522263255973902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549287205854937160) (lf 8707745983091911983112) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 210014640521278) (lf 9076870049835984470086) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12416376981) (lf 98967589650476) (lf 12416376981) (lf 12416376981)) (node (lf 4362575901) (lf 16846094424) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401323098192) (lf 1098956382188994574) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (node (lf 15637880999) (lf 9298122883533751631926) (lf 15637880999) (lf 15637880999)) (node (lf 57730333745223) (lf 140754334187576) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449960523) (lf 13153992772) (lf 7449960523) (lf 7449960523))) (node (node (lf 24740957888517) (lf 100065222246416) (lf 24740957888517) (lf 24740957888517)) (node (lf 8781505959233624260750) (lf 1044920334828765192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 9002641686692668473352) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 118753162035248) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 9298113862040845713436) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1130504671472320532) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 1107960283043332104) (lf 1827037) (lf 1827037)) (node (lf 3227907) (lf 8707908156658962727000) (lf 3227907) (lf 3227907))) (node (node (lf 237595) (lf 116559775957036) (lf 237595) (lf 237595)) (node (lf 16980091053) (lf 882795697320525860) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 127553281785876) (lf 1990885) (lf 1990885)) (lf 3277107))) (node (node (node (lf 2617434119) (lf 3375485) (lf 2617434119) (lf 2617434119)) (node (lf 10994736874783114616842) (lf 131954281152576) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 128107668906183) (lf 140750642962500) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091621) (lf 15570108496) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11611119757) (lf 138548129792016) (lf 11611119757) (lf 11611119757)) (node (lf 7717953587) (lf 85221546786828) (lf 7717953587) (lf 7717953587)) (node (lf 1761367) (lf 107761266884616) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980628) (lf 140753998102576) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12147990677) (lf 98966650126366) (lf 12147990677) (lf 12147990677)) (node (lf 12953526455) (lf 85222217875478) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 108861046964236) (lf 6510321749) (lf 6510321749)) (lf 3195149)) (node (node (lf 990895282651873420) (lf 8855256906177794457646) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292335) (lf 882796796832153638) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 17181098006) (lf 15906709733) (lf 15906709733)) (lf 3522881))) (node (node (node (lf 1188989884648439812) (lf 6641530507245635469328) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90671650296583557193433100) (lf 1835104) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772246155) (lf 138004279394384) (lf 15772246155) (lf 15772246155)) (node (lf 132507192058031) (lf 17181818990) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96217938911367) (lf 6715389547731715719196) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 698139315632504846) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 8707610875103090622472) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928128694) (lf 1062957271447371844) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10671546515) (lf 116558836432926) (lf 10671546515) (lf 10671546515)) (node (lf 1548443) (lf 1130537656955863062) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 675618014800035854) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 1315079681447600132) (lf 123156980039726) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 140750441906360) (lf 140748629696550) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927751) (lf 108862657576996) (lf 7449927751) (lf 7449927751)) (lf 3178833)))) (node (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (node (lf 11745419399) (lf 105565330604086) (lf 11745419399) (lf 11745419399)) (node (lf 117661167575174) (lf 1130511270958104632) (lf 117661167575174) (lf 117661167575174)) (node (lf 13282160193960349040712) (lf 15838576688) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5033287691) (lf 94567664025616) (lf 5033287691) (lf 5033287691)) (node (lf 91277957943850287122169894) (lf 1130493675550572552) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839167571) (lf 1130538761970434152) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363565) (lf 1071947978161913894) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 79724190736521) (lf 9297978754052024352796) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 1071941932995690510) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384981) (lf 7969885227341442498568) (lf 14564384981) (lf 14564384981)) (node (lf 141304224686273) (lf 1071975465952673872) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 14564139159) (lf 7896026213243641315372) (lf 14564139159) (lf 14564139159)) (node (lf 8389107765) (lf 15973179502) (lf 8389107765) (lf 8389107765)) (node (lf 123709958095064) (lf 891790796914212878) (lf 123709958095064) (lf 123709958095064)) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 15637717129) (lf 109964048269376) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874309) (lf 138001863278660) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 134153572876356) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652997286160605188) (lf 105562780467216) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 35737416622097) (lf 1130534357481406472) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704470319301) (lf 7305550239107557474312) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329415253) (lf 134148203872304) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 29139004465171) (lf 131951865233436) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 1130512368053829652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 8781623031379431981064) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 8781713156148537688168) (lf 3350935) (lf 3350935))) (node (node (lf 1302683) (lf 116559775957036) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 1130522264732368932) (lf 4362592303) (lf 4362592303)) (node (lf 133056612319460) (lf 882786896194338836) (lf 133056612319460) (lf 133056612319460)) (lf 3178809))) (node (node (node (lf 10134560903) (lf 3473789) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 131954818023496) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 1130522267014070342) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091565) (lf 16509747280) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 17043571204103) (lf 123154966773776) (lf 17043571204103) (lf 17043571204103)) (node (lf 16308936883) (lf 1130512367516958732) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254343) (lf 127552476479496) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298262528114529304756) (lf 9076689898154307928120) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14295670933) (lf 105563719991326) (lf 14295670933) (lf 14295670933)) (node (lf 12953526453) (lf 1130511268676403222) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 129751768203276) (lf 6241820701) (lf 6241820701)) (lf 3244303)) (node (node (lf 10551960982613777399830) (lf 8855301942174068244526) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 91269867634726) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 972859988790083606) (lf 16443613413) (lf 16443613413)) (lf 3227973))) (node (node (node (lf 9731907719) (lf 85771570872336) (lf 9731907719) (lf 9731907719)) (node (lf 130303739076749) (lf 123159530176596) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832672909) (lf 138005084799056) (lf 14832672909) (lf 14832672909)) (node (lf 131957436268718) (lf 8707691955289546227748) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 783713206245908618) (lf 7822194192156302082076) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 99517816152213) (lf 16845488142) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 972852292208689160) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 8560262135479863541828) (lf 2072827) (lf 2072827))) (node (node (lf 12282224791) (lf 131951999451166) (lf 12282224791) (lf 12282224791)) (node (lf 1564827) (lf 16845668388) (lf 1564827) (lf 1564827)) (node (lf 778327) (lf 107761669537806) (lf 778327) (lf 778327)) (lf 3522845)) (node (node (lf 10773348927599370608644) (lf 7896026217641687826484) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1459221259681832964) (lf 108862053597232) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 6912794663) (lf 129753378816036) (lf 6912794663) (lf 6912794663)) (lf 3424597))))) (node (node (node (node (node (lf 155659) (lf 3359067) (lf 155659) (lf 155659)) (node (lf 15369412773) (lf 7896107282434980642868) (lf 15369412773) (lf 15369412773)) (node (lf 15369674949) (lf 127553751547952) (lf 15369674949) (lf 15369674949)) (node (lf 15638257831) (lf 11140464678) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731907717) (lf 6420178585559972954128) (lf 9731907717) (lf 9731907717)) (node (lf 1062952877763625100) (lf 138552827412566) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 129755929673868) (lf 1130531064315183192) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129856946257) (lf 8560181053094384680996) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 26939175854093) (lf 8855220867485170778140) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025301) (lf 828747553117241358) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 7231952413996934955016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436585126035516) (lf 1071965570347958342) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 118208171532435) (lf 7379481350381815316524) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 16845832248) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 130851414065166) (lf 14967038111) (lf 14967038111)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 109963377180726) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 972878684984377400) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145191) (lf 108863999754296) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476787339) (lf 8855220860888101011472) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 828747552714588168) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1108016360619688046) (lf 14430134419) (lf 14430134419)) (node (lf 140753663525096) (lf 1062950674377408560) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731948680) (lf 109961632350236) (lf 9731948680) (lf 9731948680)) (node (lf 65424767508519) (lf 10403086356) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272277) (lf 9076689871766028861448) (lf 15101272277) (lf 15101272277)) (node (lf 141304157438144) (lf 140753058463824) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 101165137297544) (lf 8855301941074556616748) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953559213) (lf 16846340214) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 1107963581578215438) (lf 843877) (lf 843877)) (lf 3457325))) (node (node (node (lf 1006706695) (lf 3211639) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279761125512) (lf 1572928) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333810761) (lf 1130533261996294212) (lf 57730333810761) (lf 57730333810761)) (node (lf 68727060930605) (lf 127556637229126) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11610988683) (lf 109960827043856) (lf 11610988683) (lf 11610988683)) (node (lf 62125695672337) (lf 698136016963354636) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704470204565) (lf 666607517010395144) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 1071984262045827120) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981059645083369476) (lf 94568603549726) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 1130534358286712852) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 9076870015751124008968) (lf 1728715) (lf 1728715)) (lf 3547567)) (node (node (lf 10478164998020038606868) (lf 9298239971626505338924) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516151) (lf 1130534359360454692) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 90170020102166) (lf 7047258149) (lf 7047258149)) (lf 3506491))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 26941055131661) (lf 131954818023496) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044945627757707400) (lf 1130534361642156102) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298240007368016167084) (lf 17181638744) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961448974183116652550) (lf 7379409283991684235292) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638579237) (lf 1044920335097200652) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 17180983304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 1107986671322398776) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 109961766567966) (lf 1237015) (lf 1237015)) (node (lf 499755) (lf 972862741730230294) (lf 499755) (lf 499755)) (node (lf 15101304989) (lf 738667310071709708) (lf 15101304989) (lf 15101304989)) (lf 3178773)) (node (node (lf 999886538786652302) (lf 117659421818926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187618913452080) (lf 1130533259983028262) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15369543845) (lf 1062931982679932950) (lf 15369543845) (lf 15369543845)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (node (lf 1468229559387750471) (lf 138004682096688) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16577781959) (lf 17181229094) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004101) (lf 9297870661063897497616) (lf 13490004101) (lf 13490004101)) (node (lf 26941189316623) (lf 698134917183275016) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192777) (lf 1130537661385048152) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 91264834207782) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44533509398543) (lf 98966515908636) (lf 44533509398543) (lf 44533509398543)) (node (lf 6936804533563976614036) (lf 1130512367651176462) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106603593) (lf 882780299124572168) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445872513900345000124) (lf 8560262136579375169606) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782210711) (lf 95669054717996) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 16845946950) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 8781388847497343172622) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260709))) (node (node (node (lf 78582687194285503361908741) (lf 3342697) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11208532105) (lf 9298113876334496874550) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852103) (lf 1130534360702631992) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175145161) (lf 134152767569976) (lf 16175145161) (lf 16175145161))) (node (node (lf 15944059559947) (lf 98965710602256) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071952929991475342) (lf 1130512367248523272) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610181) (lf 140754334695542) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 972886377069330480) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 1277980) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 1130494775867523092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 1062924286098538504) (lf 778333) (lf 778333)) (node (lf 3162371) (lf 1108016358136594512) (lf 3162371) (lf 3162371))) (node (node (lf 118759605059720) (lf 7822320301741961707564) (lf 118759605059720) (lf 118759605059720)) (node (lf 12685058205) (lf 90170355744804) (lf 12685058205) (lf 12685058205)) (node (lf 1594336947366314084) (lf 90169885884436) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3244337))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 3154485291) (lf 8855401031261475225664) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 1130537660042870852) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057873069) (lf 135253218738246) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11611021453) (lf 116557896908816) (lf 11611021453) (lf 11611021453)) (node (lf 1466419) (lf 738675560435449868) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 90169080578056) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461493) (lf 140753461166128) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516339626131) (lf 8855220868584682405918) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 1130493676490096662) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 90169349013516) (lf 1663131) (lf 1663131)) (lf 3293449)) (node (node (lf 846763051944411276) (lf 7379517380278345973806) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 91269867372582) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 118757322850326) (lf 7852564549) (lf 7852564549)) (lf 3408193))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 1736788) (lf 59926672416805) (lf 59926672416805)) (node (lf 181426532737034) (lf 118757658394704) (lf 181426532737034) (lf 181426532737034)) (node (lf 7449927727) (lf 17181769832) (lf 7449927727) (lf 7449927727))) (node (node (lf 96216999387271) (lf 9297870667660967264284) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638464533) (lf 1098963530625744908) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 7305658325498614562824) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805995245751) (lf 1153030369411907652) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47830836371463) (lf 131951999451166) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564861) (lf 1130533258909286422) (lf 1564861) (lf 1564861)) (node (lf 2072797) (lf 140746884251660) (lf 2072797) (lf 2072797)) (lf 3211543)) (node (node (lf 1351717) (lf 8855392014166615818286) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 1130537658029604902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 11006246948) (lf 7047274567) (lf 7047274567)) (lf 3244363)))) (node (node (node (node (lf 80273610948740) (lf 3514795) (lf 80273610948740) (lf 80273610948740)) (node (lf 1324114369164140550) (lf 123157382692916) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 127008023060679) (lf 135250333057072) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 655408) (lf 1908841) (lf 1908841))) (node (node (lf 1646729) (lf 94567664025616) (lf 1646729) (lf 1646729)) (node (lf 34637770711055) (lf 10402988040) (lf 34637770711055) (lf 34637770711055)) (node (lf 1513271052884049936) (lf 1130534363923857512) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 62129454063665) (lf 891803991053746214) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398537) (lf 100066027552796) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857884217955877012) (lf 1044920335231418382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054346960968) (lf 9002893888271801679880) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 210014103650366) (lf 1153056757825585222) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14563860629) (lf 9297969755648862617644) (lf 14563860629) (lf 14563860629)) (node (lf 8389140541) (lf 15570526312) (lf 8389140541) (lf 8389140541)) (node (lf 141302345490649) (lf 828740402130911246) (lf 141302345490649) (lf 141302345490649)) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3260783) (lf 10000375941) (lf 10000375941)) (node (lf 15637733513) (lf 123157516910646) (lf 15637733513) (lf 15637733513)) (node (lf 48933166964745) (lf 891820488761327684) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 118760409858116) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887580933094851559428) (lf 7822239221555506102288) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416622125) (lf 1130531058946473992) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762089264516544363790356) (lf 9076428662987640897544) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 127550328799280) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 117658213859356) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 882790749048438804) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 140746615816200) (lf 1810643) (lf 1810643)) (node (lf 3260675) (lf 8781695132953935151192) (lf 3260675) (lf 3260675))) (node (node (lf 253979) (lf 131952938975276) (lf 253979) (lf 253979)) (node (lf 16980091037) (lf 891802896575283236) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 129752305074196) (lf 1925351) (lf 1925351)) (lf 3424565))) (node (node (node (lf 4764917767) (lf 3391869) (lf 4764917767) (lf 4764917767)) (node (lf 11745468587) (lf 9298239982621621616704) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 108862053679174) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175177957) (lf 15838576720) (lf 16175177957) (lf 16175177957))) (node (node (lf 6346382602072256233604) (lf 116557896908816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11289920813158069854226) (lf 882790748511567884) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48934106587207) (lf 108860778528776) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041812513980596) (lf 7305793459875714990136) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14295474325) (lf 98966650126366) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 137998776008726) (lf 12953526455) (lf 12953526455)) (node (lf 8389402717) (lf 9395896332) (lf 8389402717) (lf 8389402717)) (lf 3244301)) (node (node (lf 8117414155484147122316) (lf 100067235512366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 1130511269750145062) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 7305658333195195957270) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 1188989885118226438) (lf 6715317483540607893520) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 90673421238059478307651620) (lf 1966192) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906463941) (lf 138004547862608) (lf 15906463941) (lf 15906463941)) (node (lf 131957436268774) (lf 135256305746036) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 6420178585566483398790) (lf 7084324429206577840156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337380) (lf 698140415144149006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 828737101985349640) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 1071964470836330564) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12282159251) (lf 9298113863140357341214) (lf 12282159251) (lf 12282159251)) (node (lf 2056381) (lf 1107970730551590934) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 90169483231246) (lf 6510338135) (lf 6510338135)) (lf 3391773)) (node (node (lf 1315106070263595045) (lf 131953073193006) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1613893) (lf 138001057775664) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 11006509092) (lf 7449927719) (lf 7449927719)) (lf 3211601)))) (node (node (node (node (lf 2483101701) (lf 3260771) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 7822284278442500816950) (lf 15503581351) (lf 15503581351)) (node (lf 126457260597382) (lf 891813891691561016) (lf 126457260597382) (lf 126457260597382)) (node (lf 1621353597059760200) (lf 15972810800) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5033517067) (lf 9297933711458680799248) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 747682759421771784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 1130534364192292972) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363561) (lf 1098969576328790054) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 79724123619464) (lf 105563585773596) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772796951) (lf 1130534357884059662) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622509769) (lf 8560181037701221892104) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224555201) (lf 1098997064119550032) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12416360585) (lf 100067101294636) (lf 12416360585) (lf 12416360585)) (node (lf 4094009373) (lf 16846274670) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942040) (lf 972855590743834638) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 15637880969) (lf 9298059838636526469184) (lf 15637880969) (lf 15637880969)) (node (lf 44535120437257) (lf 972885282054144068) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 135253084520516) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 7822284257551779889168) (lf 86321394720907) (lf 86321394720907)) (node (lf 62126769446959) (lf 1098963530357309448) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704738771141) (lf 7969633025762309292040) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329415221) (lf 135247849717808) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46731190509587) (lf 138548935098396) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925142) (lf 85222083919892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 8707908112678497615880) (lf 1827027) (lf 1827027)) (node (lf 3375365) (lf 1153051262549065832) (lf 3375365) (lf 3375365))) (node (node (lf 1269907) (lf 9298113870836938735660) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 1044925283906158628) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 891794095449096212) (lf 1876069) (lf 1876069)) (lf 3211577))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 1638472) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 1044943975603830854) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177901) (lf 2097232) (lf 16175177901) (lf 16175177901))) (node (node (lf 25840603766799) (lf 131951059927056) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388627) (lf 85221547048972) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 129751499767816) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 972878680488017976) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 99516339626117) (lf 7822284265248361283614) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515701) (lf 891797948437413910) (lf 1515701) (lf 1515701)) (node (lf 8389369885) (lf 134149814779916) (lf 8389369885) (lf 8389369885)) (lf 3326223)) (node (node (lf 10551960982613777399822) (lf 105564793733166) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 137999850012710) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 828744800177422358) (lf 15906676933) (lf 15906676933)) (lf 3293509))) (node (node (node (lf 110510650499207) (lf 7822122127965194256400) (lf 110510650499207) (lf 110510650499207)) (node (lf 846771849111306380) (lf 131955623329876) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15906414733) (lf 135250333057104) (lf 15906414733) (lf 15906414733)) (node (lf 131957436235950) (lf 7305793448880598712356) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 783713206245908614) (lf 8855211860285916020764) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702322573477) (lf 738675560569667598) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571270) (lf 1044909887320358920) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056435) (lf 8781623064364780814404) (lf 2056435) (lf 2056435))) (node (node (lf 14429708439) (lf 9298239963929923944478) (lf 14429708439) (lf 14429708439)) (node (lf 2056383) (lf 11141341222) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 108861181181966) (lf 6376054815) (lf 6376054815)) (lf 3359007)) (node (node (lf 12148121765) (lf 100067638165556) (lf 12148121765) (lf 12148121765)) (node (lf 11953940565910847266820) (lf 138001997414448) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 108203214782563847118569510) (lf 130852890460196) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p28540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x435e2fe8216a1ab116c2055059864a416403b50d3851e0852868c289020117e62fc84dd082920be417879ea1430c9417987bd2141433e00585e3097e102a866c80d0f39432e2a08482a19316ec33c50c78c121bec2dd8680a18b187c861d035104d43061488214a17f199c2dd86d4a17b173c25783fe8a0f114c81b45058a0a14fc2834fdd80da3f7285dc49f0a0542e635785e30b7942de25883fea16b178c25f9038a1670cb4850482f8f9620bc30d4d67803e006c6b350b18bf2139420a50afa116013441690ad80ea1d3e406874e8687183c030842086830d041bc8342a1570c9c10b904d0c4142a63cc875d90921d72853c4f10841429610a90a3a0ae01d2850c5f100aa085a84fc12d064a085c0b9879b0ee320e43b8431980ce107a18ac31906e20c5284ec5612137160c2ce509982fe161c281509782ae15b4266509589de106a849c39707220e4c4cb5091877e15ec80c46df8d8624ca36cc6df0b6a1b62847c5650e36168242ec85d0f4f20fc3d3508d8e4a168a845c5ef0c3d42262f3820ca10f18dc33c50858142035a841c6af0bc61b5a840c3d707b208aa83fc3d5067541f62d885b30cf13d9e7b3829ea0f71f2c417507982c20c4a83bc0a101f53aee05080f68df31bf439346f58dea16e437c4eb99d723aec3428eb69fa7184411545a587a23f4a2d1c5a50a6a168a83ac86f0f930db43eb87c8a0e70cc4838c8690f77213c3dd506f8de61bc419c850083ab06ec0ea506d8b0a1672835c4a10d7141a605080f8a0cf096400b5047809a411a832c327042d418e1e883eaa0c317f4209505f80b21052420c8391081417616c838ca0b718342de5059842e415e33e8748996f045408b8cb6a0ab01cc3c5c78b20a7214c3a547af90921eba828c61d209f0854826c67d104d412e42887aaa09304546af50478826411603990438fc621443a450418026005407c503f889610c4557503d84ae0aaa81dcc3105de2d223fec84f0ff940e622e9037806a102a35ac5bd0dfe1ad42a841fd9f7207f242bc3bd07bd1d0642b87411022163a81ac8510fc540ce29e854f090940c6155867aa05f180431846b18dfe1ac2816c5c5087a0ff2815c7570f191ac63588550a0530bbc2e3802903f5409e2e284410c3d1ef61a5879510a21ef2812d025022a041c6c050259a96043c6ab50238da21c3a810c17f0b0e07b27b7c3d71edd406680c858ea03f15a420184849ff30ef47fc501d8d9a1b1c2de501b8b2240661f19017902a205c3e941e9837a07a280ac1b50b1e12cc0e347118ade1c421fac6fd0e1e1c4435785dd0b790fce1fa836f07e5404e25380130a061404808c60f083d403e00a80130b0e03e2399c74b0e6300243998730a00f01ac803500d8b22402e38b90099eae203a803c4fd1f9d401634685eb0c41400e2e381f8a00304440898e16898b12f426285509fff0b841c64ffd8ad212227fdc2d906793fe61cb83e29fef3fb43df4ff58082005a7f9c49f0aa13fa67f485149fe311443c9483390a220ca7f7cb1f163a15423efc80d0fbd3fb6429878a9fd71abc37b47938c0a107a39ec73d0f251dae39e876a815707040554fe99056201641c88049fcf02a407c480185e6284a3bfc8010efd3f96305861305591e1e7d88b048e8f1e1c2c8874710313f8e00a81909fb33f643bf4fe18cd20ac27efc6370ced3f76309841e9e97159c7a54fdb8766074a7ecc865101d3f5e0a6815b002d3f562dd86d69fa7095c15841d38ada074a7e8c56909953f3e30784229f7b3ef42c84fcd86c23e6a7e5c61308453eee0dd8fba9f93184c115475790921d5a3b4c8390ed120c642488309f8f1abc36a4fc58ac612127e1c6fd0e213f0642987da9f7f1ddc40847a590b21e927decf5f1021200643288548fff205c40047438e861ffa7d7c1bb1f5d3eee2b883a903a93ee63ef880d0f213ede1d38f949e9b15c47a64fb582fe06ba7d7c5731f5d3ece3ed885310513ec60de81c101f13ebe1db81d4907b18dc3334699907a1a627d6c7b7109e216a7d5c25705593ea630186309f4f16c43794fa58b7216ec33b4fa38b6216cc33b4fa187ce217a7cfc0ad0c7e3e52431c6090de520f6431886510793e061cf8f809f3b3d5c42a4f9b874e0faa7ccc36107d53e5e1a2838105693e5612b82849f270dcc1564f918dfa0ed433287129f1f3de41f04f8d8f9e1dde42c87769f1707fc1d6827e9f1312742734f8785920f8a7c2c13b0d7613327c1c64704f13e062af86470e0d3dfe16c8f7d84ae0eb41c64f7b836a157c0e34f799ebe1f3a7bbc3af02aa0f927bac359035d3dce2af87049ee305740d84f6f837a05f40f44f6d8bae18c233fc5e3081519f6428879481ff19f42db867e81fb03f400880fe9ed721bc1ef87d58e8e1f527b3cf670e2d3da61ac8081030206ba7b3c86b0f5320fc3d44f65944e0d245054f63826a005a0f5c1bd03d53d8624f84cc9ebf216442b4f5d8f9a3d6e432877e9eb321b43c2c8170f093d5e43288629eab0fac1b8833c86b70d6c1d283ea9ea70eb41404f5187c63d3e43188650f993d360dd80d51e970ecc0ea477b8af625c23a2c3bd072a06d415b83e301661f4c0e483e78e8a1dea0e9c1bb02ae074a1f2c1bb03a50d8e1f3836307c93d260da8559072a071a7a3c1b70af60efc0ee4595812e06c22c9c471090514be2ca852f0b25) (ReplayFast.packedGroup 6 0x5c4513516380c21f9a883d0e71bed358e6fb8d63024a234a876cdf7220e0184876515f88e602aa826cbb7177215427cbc3d51f2d3a061c083449cff1ce43ce45179cfe145c018904d1bed39fe02e8e7f0fce145c01a8df703363a0273fcdf70a2e00d40188e7f209b021c4638d639ac635da73fc05d1cfd358e08781091ac53a1e7d991349d07413489a4e7f883a3a0c743843d1cfd145e28b915e8fcb104c3f291618fe2125a8afc1991be1441e8838df6a2bb170c30d51438bde104a890c051224144f62f88214a26b171430e51158c16108228bc19b0a2d433683090cd21ad145e28b8df6a17f0ba439f45178a2e017420e90e7046e42fa28bc19b0a2e0174883c41d21d93a0e21884271d0542fe6bb8df51bda37bc7c1c053217d3a267c190609bff170c31148598d2e1a54744451790b2064c0488df91aee37ec6fa8daf00a617bc89d84131be640d428b88270c421254465485980ba108488688530c1635dc6fd8ded1c0637fc0288858a1db37ec2188df4a1cf37e42178df4a19302fc00b50bfa0c217f41478f82a15f3e8c81750ab9f4a4512854c72107e542964338f5f1f0141be2c281ea9fc73f8c06b50238ace074280ac0e7215208527c1c7eb0f3e0852740cf831d0a109c7404f83887610bc73f48658ed2002242cc68b1095214e30984208fcf181421045178bde104c3f39035100a209c28b908b095a16fc20548518ab24052427c61120dd212e2f890aa9093012c852483f887242ba41cc5f1228520962e09114904717c482748218be244f240fc609219120760259106902f0e847c14815886a4462406c0472241202e19390e69013012c869480780b243b2401c05910051fe637e9022838f06d40e341d9836e07620efc1b703bd07260da81c8839706d40e541c5836a07120f0c1b703c107760db81dc83b706dc0ed47d7888244d23bec7d70ef91d8e3eb87628f8b205c3e24133902e04ca3e5c81710291cee3e5873a8ebf1f2c3af47598f961d623a8c7cb0ea11e8640687a08e73203439c47e9901a1fa23b0c83f0ec117fe42785fe8f6f213c3db47c390b21f0a39fc8590e7d14ce43285328e6f20e439b47f39072212a3dac8490f691fc642487f88f67214c3d942d790a60b5a12ac85304a91d5642987548e5f214439745ff904a17fa2d7c8230b5d1fbe41085ae8fdb207c2d747c7903a16ba299c8070a651f1640585328f872024299446f8fe611ba3dac7ef08dd1ece3f6846e8f431fc4237436d8f8e0db23b2c7c506d91cfe3e1836c85af1ecc16b47378f6a0b5a12ac7a104a904ce3b28132805f1cfc01740098e6e002239ac73500111cbe39780088e731ce4004473b8e760022385c70b0bba42fa2ddc5bb0ccd412e0dd904aa2b7182c20d50ff80a643fa8acc56720d9427628c909ca1af016486b50e9886e43a2835c6ff20d5418602c9060a04306f481047118dfa1c427cdc3d11f353d2e0dd8f4a827306fc09c46b98dfe1ae20e7c1bb039d07460dd81d083af06ec0eb463d8e0218f2387c6fd0e1d1c3637e870c83cf06f40f341ed837a07b20f2c1bd03c91c4e37e87129ee70e8c7b9510d8c1e44327e4c06d1f913e462b78f90a2af0e041bd833ca18b17bc862840ea2ab127c27f515382ea005a89fc6830ced44ee220913e8b5316a433842878be244ec10b428385060dcc143515188a6107a89ac02b2269453e00a80d6a29b01848a5c60b083d0d0e22b84ef06853dfe1ea8f7ea293183434e86768f3f1f2c3cf514788e61222827d0050522413a426c6ab09ca0cb442651458c121bc28a1c2910d1a41428a0c0a901f544fe01590271f6644d2426c1730ee71bb44268772a27b01e489dd04d0c3d44e6861861ca12b183c84a513790221fee42c87faa26b171485b4feb8c220cdc7f546b18d62154409b84aa9f9701b47e550c9a1921bc2899c299042944c62e1861ea25f17c487a512d820a01ca895c06906723f4a894c03f002d449e00e8074a24b137c20a51238c26447a890c5f121a5447e0338422a23b17142f5868d0c39446e0888072a233170c845507b8ea241ec30e5117a0f61d4288ac6930c39444e3ed8074a22304b40b944f9a0ae01c227ac4f909e9443e3028425083d11560358454a21b01ac27e8420903719c42d7883510a6206a84fc055213d442e2b484cc800f001c07351098c0a43ee030841ea1cf012c2fd90faa01b15e480648478be618cc37690e7108d441e19387bd00f11d6e428875aa20b1e541665103802a040286ac5d921a9210e3cf86c50f96210a86ac4c121a91f0643287c106d9439630290e4a2031abc37850ff8bea104a401c32521ad1f8e3f188511006145287ec60508b2107a87dc0790d56134e376884d0f3d133e267853709a543ce02c90f2a1f3039c3ae87e4a09715b40e84795a0961e5287bc3cf06760dc41f5476d90a21db287ac325042d43ce2fc90cd00f143c6319864aa14f135437a44558c0a115485350ef851203ea876c32d2162435c866d0cd0fd143ae23e84790aa143962ec90e489eb13d42a850e9809a17e2843c69b210d21363e5884ca1cf214c40d85ae908b21444225065809601e62fd906480ef01dc0008078a1cb114431850e38d36180433d50e18d363f7a86fc7770f01414e12f838c8fb7414c3ed50dd839a059286dc5fb065a085a86cc60508aa107a86ac03f21a9)) (q (ReplayFast.packedGroup 6 0x7a20c5c3d703160792955c559253a4aa67df858ea54f156494e87639f7e1642231c52f02321d8c40c44178c4a105c23152a581a2075a951c5470a82140a950c1df253f3f642c7529d873e02cc0e44d09884e10fc684529b84360aba940c57325014a660488128a52f179410652858ae64a12159c35904420902157c2b306f60aba94ac157209549961d79264a52702b4090529184360d02769c6d91da5078606c81e0a51f055c265528d87aa086c8abd15705594a2e06c8120a513176c10652878ace3dda942c15525014a0e0668faea5030edc1f2527f9e9e1c5293ec0cd03a149ee2c185210b3949e60c881aea4ef129c09c527587a23e62939c3a922ed49c61d58fc2a4df0eac38f83f08ffb1ff442d526d8cd649ae1e685810e2d49a60488120a4cf0d5c831526582aa073a917c13b245d3f8606c8fe0a4c717942f087129f7703347dd5261876e074a17cc6c305f11ff63fe84b8a4bf089483f464f8cb2193c2de525d810e04a292dc3c10e2945de1e79176a4b30e743618704a4530ed491452578ac6167292ac6070c61494e3358716a4a3033c332922ca49f1504244524d88e61224925c4852493177c20552479ef21c1a922c547091141c68388714a487033c09452418ace3d2c1f280370186052400b42f9873a0be4382523f8a42168a914c5652451365607e8d94a47b128c09c52298e3648a291dc71b0b4548e61b08081035d48de0aa8312a46b07fc1885233874e485a918c49f0a0148be35d8312a45b296c244522b82ba0c4a34cc065002d0cbe335869885170a2c19752298cba3f0a913c85f0f96162a912c65f2447033c14246998d321c5a910c5851edd0a763d4829ca41b0f64906521f879a1c5490ecf5903bd486e307841aa4331c7c5464fad8dd62a1217ccfad05f1485e1e883f0a42b0f4415852138dd61c52908c53f0991483e0a281caa41b03c4837520b86c20fca3ffc7ff10d9482630790faa40f059c370833ea40b086c1554dd78ace0752665c06b08390fbe1e7835707dd33266eb8ccb00b2015c6644ccb9bae33bc02a8cca9baf0124025804d1bad480e02584370bfa01d48218414a403174c8d8516388b2458a7fbd1c505e23fda8ffc047021601c28fed1af0f1601da8fdc02d238a3ee485e4f6380c63d8a8fcc11700ed47de09a8ff4a3eb17f410a51f3a362044482a51f18e9e01da8f7c06522fd440e0319103032147b600f811120aa477a800d00100ed1d962f8804b227a085c16883c3053e1ea43b251eb8be2171c34b861ca3d3019c8a54d77896a35da8f3cfc1204f00848e747a38be2187a14bc5f1204d09e62e3801f0be2011c3a587491fda19f480181fb101a44f410b82d107320a5414b87c10f4609e28f2c2ef03e947462f391d0a3c7174417a80710f1607ea86ec03721b9283e2278a0ea3c3007441f51df8b8e46c28eec3cf06b547668ec8076a3b701cc8ecc74f2335475e2f78439003e18ee2e3907a84c318ec13051d58b8e17ac346919f236144b600d80472259474e278844f10a54746020840aa0f741ec03947698ed207ea8e7c5c507f944e62f5868b227142de2e990b6898f00fc26351cd8ba246c2860c5f72181472e13680b8a39301b47f851c585e247128e3c06b0f2547162e881faa387174c1fe51c18bea006c08990468c7b11c431e51bf85b20cfa7fbcff706951da63b48146a37b17dc025810d053246ee0399057042946e634b84310c3946de3978753017146d62138f82a27344e420951b380b604740509186a363009413681f8a35f00ac17781faa1eb015487a51ad89e2459a8cec02d085646740fd51ab8a6a140a8d4c3ad1f29469e0678486a34b05747b051a382f204e28d0c3d106b5467e7f688290c3946767f688292115466e4168620a33314fc2ce5197805a174c85b82ef0fc21cf40fd519580b217f4860434d85de40a47fb834c9ac718046b15193874e0fac8c8c37b05091f8e89284df0fc51da63b4878ea31f05541d7857107c9463601685c723171874741c8291f820ff23dcc5f11d050cc63dc8330891b012c8934487890e14e424651898bfa01641488e88896300ac25851878bfa016433e90ef0429461646d88dd2307143446b51818cbe1a8a3f2c5ef08621f928bfc2a722fb18341154e879d0e371a8bdc3d7067d45e625486b70271449602b9124a2ef0d5c1f551758b1e1f0c40850f980a643fc14990f8a2e70b64187517184be16f2897c139002d441e34b8620896312c41fd50ed86e6075230cc5c30c31439e02a912ea19b182c2114517812e145a741d1210d2e3a0a6fdc5c50c3d37b62b1848282a3054409c4dc7804e40b26bbc5cf07fd283e260840a8ebb0dbc1a247358e6a039a311c5410b41145e6bb862322ce1d7428b8dfb034a08dc6fa8dc71be2283c6f64dfb9bea014c6fb8dfb1bde17bc08786970fc936be1d483e48c47459c3ae8622941f0c94866475d9bee283c3ae4d638d3e18c2507cdf722ce283c0d090e6941f358c0188df7220e069485a831521da176420585271b5e37c470082f3141e124404888aea2df0b7c09c5107a2ce441a6f9c57103a11d768b38df5084e37ca39ac75d0e6945b62b48df98996151c2424a5b8a821672311c5171b8e37d46fc84df14b5188631185a70c4145ae2c281e6a2d304b4011809b0e61131e263867ea2cf018420e516594ca) (ReplayFast.packedGroup 6 0x1d2c2e98fed187647949894a8f97062afc5628231156923e60df81c1208a3fd48ea47ada1c22baa2d4d2cf17062afc5628ab5037e07043d68a8f11f22a6c7fa8aab0b5226be30090e08b532ab42138027022a07040de8abb0d1e17d4981931915261fdc3fa81011f8220cc14485a907f923e63d688f9135e2a52553c35f048126be0df81c1225240ca47cc375070e07bc13f8a8f170609b408a8ac5157e2ad4967837d038206f409d889515761a3c44b8aa725f2048a44acb83259e2afc5628ab50baa4c323d8c5d511f11eb69678b83157e2b1455a85d50a9e06fc2a2853d0a9607049848895084a10cc21f8adb186e3fd4826826d0f5a1ec463288f98d3640ba3d8c1c1037a1a3c97182cd21a22c323d6c01b0f5a1ec43aa80058e9e02e40028070912b2e0c9848abf158a2ad444a8adb009a06fc0e088f9159e3fd48ea8ad700e61d2c7e083fd0b4e411a47cc04d259e17545c1801f00e61d2c3a68fc10fe2470c56b931915d61a6c64a48958a9e14f42428bbf261e06fc0e0801706ea0e1c0f7827f1706006c9848ac5037600fc2028409112a23e44d7812322fe2cec0a280770f1607d28bfc01b038206f402691c123e601cc2d3874b1fda07d408092d7028a2cb45a2821b22fd4c3e5c18abf158a2ad4967854f0a8a14f42a5930f209a17548e09316a6331a3c24b4bbf970609b49678abf158a2ad42ea8bbf23824c3c98bcbc5261b1a6c8198c958c0206fc0e08017080a18c25dfc26d0a9e06fc29e81c1261a2eda55ac54f037e14f40e08ae7156a09b45df4ab595ce2ad46398c5f2612153c0df853d038232545dfd30d177d32560268433003607040de91c100e647cc64a874b0b4e1d549788b1725ae04041538be2958b2afc5628b96a62b4c5461f843f18dd4c56221844918752b162a7853d1fe21212553ca9506ea0e0c11a8aa7061e0bbc4c986a115894c4e01f8b3ea60f2f7421f8bd489f3012c27c90c0a5cb1a6c87252db95a62fa45ec930316054b2615692daa3ab006c0108ad691832e242168b8c914f0dd41be83ea9127229c44d88930576230244dc2b7057e226a453c89123aa229a7eacfd50ccd475616288a0a27f17d4823502ba05602e2822c01f00362b3a6b3c04d208a43a255fd13f157e10945c181bf038247547fa8d67151e2a6c558826d004a477c218878d155a1d5c8f492f11525359e0e081bf157e47547fa913f084a2e0c225843915be359c6fb8c5723be47a43c88b110e9e47fa89fcabf037e070489f8ff523ab4754222844b18754756558843d155544fe55f8b83038206f489f8a8f15762a6c558868d04da477c08a878d0f5e4b8c1668a93051204a407b513f889a11142258439261230ec6378adf1ace31e46fb8c570d1a09b48ef878d0f221ebc3a782cd05222f748e98c8ba5e62d8a5e5cc8b223a30fa5bdc74b1f82473a55fcb83152e2afc967930916f62b8c56f869725ca4c1c56785c7003e4b243a7882d0c3a17a42f691d517952dee2a7853d038206fc9868b83152e44fc5bd5311866a092a987c54f037e14f40e0930d9fea1212985c0b10e5d4c1e0df81c10bc23fd400b8ad7003200f456492c90e961d3c7e0882d1aee447489a8aef15d617b42f8863715e62b4c357905aa5cb06fc0e08adb260e17bc0268ff515ae00849729134a613045c0888adea60f2b3c56d91d7809a475a982c073009a2e32981c09b020e43e28eac4ef08453fae2778fea957f2e0c0df81c1157e47545478aab1fea2a6c8ef8fed1052188434b8ab0a3ab2e245c181bf03823fd48ea8acf003e4c0c416874f25914c0e310869715bd475689f81c1037e3fd4800874f105a188434b8df6a27f044400d826d23be47b43c680050eae02e25e5caf3179647b48ea804b008e329c5f892eb16452afe5c18abf259d42f60268414957f17140df81bb227e187c89d8829105a3f047f6874f260e2a3c54a802724020ffc85e8a9b095a2afc01e830d02c944fe2f485eb26061d2c41493050c4218dc89f5303837e07047e08fed0fae4c0c310882d0e9e4c1c5478a9524022a6c01e8016a60f008480092c8a60b2aec8008aeaa60717ac2f485c50d064c0c7ef8abaa60700841fe53018c6e416a97fc5c50b8e2fe40208baea5fb17b430f52fb809a01d297cc2ad02014bde342861aa5eb1e2c03852f3809201c2978c09b020e02e283dc04d0d26170421c85ef20f54bbe212844b23d2317a976d2ed18ae112462d52ed886610dc63747db87fa1f6c03952eb838206f41538100a5d33fb43d652e78af64a82972d11700e54b8e149810705994b8614885f700960b343ca8214a5bf4b7c149828f17d14b7e2a785450a7a152c58192dd85223fba96dc1c1037a040296cc1bf0382005a96bc1c1037a04047d88289020646ea96ad05700e54b4e1ca92d1877e0f822d5c5ab0c354b3e2a7853d09114b368cf9002a5973fb4414861aa59307040de807723fe040c07c8ac68ff315ac1d887f8a58f086c1ac8248a58b05741af81ac8caf144c465464d8c9a195c2de52c38aae3e3c38352c19f5e00dc940418d830e063400b44178cb615bc24f851b0806105c264859320394afe2bc81b50ab21f0a95ec25d05614aee36486cf0b794ae61eb8587031e07a295bc5b90b621b6a95ac46b08ca181421152b38ab24a72958c3d702fa0792957c58702fe079a956c58702fe))) (q (q (ReplayFast.packedGroup 6 0x220646487d101ca2e6c0df81c125de11fc5668aef00e61d2c3a48fc10cfa2c848168bd5101a005c033888095df06fc0e08045002d2b365cd81bb0382040c08b80d715de3ee459048c98fa203940378b9b0032008400f801d25de11fc5da8b370bc209f4106830304911f460728b9b0fa223245668b51804211fc5c44ad395aa2e6a566cb9b037607045668b5116d6040c06b8b5504c609f43f08ad31bed2dae5a88b9b18ae01340398b678e963f045aad1cf15a92d4608b8b510e964c125a8cfc116a240b45c44b5188fe2e6a566cb9b001600ec01c80cb159a3f048e78c3715aa2ed408b8b238d2e475a566cacd0e9601d2566c1c1037a0134025804717b22c3415380f691932e6c5fe804d159a2324039874b1f822c8623f8c01205a2fe2577cb9b04c609f48018bae959b01345cd88c902062e6c0dd81c1159a035c23f8c0104c609f45fc902d175e1f84569c73d20052b3601d8bf925fe17bc1fe84130fb11f46072806f17361f440818acd17fa30340268ad3181a06ec0e080d708fe3004233865f16cd2b4e97f913918012b3608b8c7917362b54010911d100f171474147d181ca201c3e88acd16463194569911d15cf47c44164ad395a62e6a56ac47f18752b365cd81bf038200640018021159a2b4c87c869911012b4e23f8c36959b11fc624488188fe2c223e8c0e5173623243e8480781ca2e6c40385f111022ff482388c9804211fc5fc4881900e2e742f8804b209d201e072806f17362f3c5ec8be9009a1a348eb8bad0bc209f401c8249041a0c145f68bdd0b8644e2072cdc701ca18662d4838706fa019415690e281cb18645cd86370b52371c031806501ca2bbc44088c918be2f8c5b588072612326a464c0e51b8e2bbc56b88c9159747c43ce48c981ca371c30c8aef11022e6c31b85a900c6019498488c917b22d7c8598c6a919316a46e3806300ca011456b8acb15aa006c0398749206a232434b8bdd16c6201c63f48c996aa42c460b48818b52018c0328045051203bc4408c5f17b22b3489e48818b52011456b888115ce2f8c00d85fd237522062d4804515ae01bc0dd8b21159a44f45e78ad316a21a5c00d8881119201cc12484690e921d340d187af165a0b34096930a959b16a40228ad70f3a1d3c039801b15992c8656f8bdd00364b5489e4aefa40231cc21c8c568c3316a46e3806300ca03940228ad70d0644b48de90d121fe0a245908ad70b5201140728dc700ca018c34190d123b62b9c5698acb0bde44f4357867d15de209c30c51db8b52011456b801b00e61d2433e85a91b8e01940228b97227a2dfa8dec64d173544b6341860915aa317c56d8bd916be315c635801b08964b548594ad59596006c8968ad517c62dac4038c9aa25b10e48ed4acb95ce2b2c5698af30872201a87fcdc721c701bc87150d198be2b6c62b801b0896476a209d03508253ef62fe88089b8f2b5c0378c118246234a591c5ef208d2c8621c8ad5886631ca563caff21fe2f123e8c7d117fa301c60685eb208d03962d4806f00da03941224a8f97c62fa488e8bd481cb01bc2d4806d06fa019c1c382ab00d6011456b812315aa2b1c0728b1708962c42072ca8f08962d8c56f8bdd0036026c14780e4951f2b9c5b58be3151e006c04d80e581ca1d249794ac780ce01ac0368045158e2b9c5b58b1717c62a3c9814ac7808a01b4035806715ee2b1c8684af796222d8c56f8bdd1822006c04d828f25f12b1e5cd86370bc2182c2de806700d601b402286971b8e2c0c57b8ac70be2006c03987490e9e19f441690b30c3a2c8c2e186af1641371e0368c110e9219f48908b7e982344b45664ad586fa16a4033838700da0aac0358b9b179e2c146038ad516aa30042f8801b089646f48968c0d0e961d243a786370c163f0433e882d1b8e42cc5fc8c17217230442e1861d0d0619e25bbcfbd0e0d2dc696d8bce800f001c0b94b678d1629724f3c545070e0df415a854b0a022d9c57b8b5116be2dc45bb84dd0532279a989c00b006216a2987c65f01ad4c362a281670a9614241be838705562c145fe8bcf181a305c14c84e513cd4c26304867a8ed3174417a8768a607006c896809b25f303943a452ef837e07040368016a5d311446b15055a0aa07e280ac2990bee4052072c75b0cfa084407281690e5d4b8e2958521083518ee22585f10c754b3e2c081dea593040c07e520188664bba8e0c5c10c39467e0328100a2ff300463c90c117b944a62af83a30e0d44167ae83e0a1c706f409480fc8fa3301c21c8bfc87bb1f3c1ee47a78f4e1f42868d2df114941168ef8fb3a5d20b3264ac4332381321614891052181316e077867a988721940a34bbf9f6644c256bc5a917062b34083811115f6016c54b4abf805a174c55f9200959f0fac4494ac5959e2b14215844118b52b3e61b8c43086a30fa562cc5f0852321255fcfb907f92ad68ef85c7233d2a6e218843d186d2a5622991e89527153c2a2853d0a962b6c136904c951f2c5c1478be291f318dc87145a98b52153c29e8485037e070401a8016912b0e1c1be92c88b532e0c1c3837d038206f42d48ab12612225463c88f9055a2f7408082910246229247cc5a915622b1462b804d11f22e0c9848adf157e2ad40df81c1151e37dc136823518462a5400b804d152600fc2168c3a952b308c59f92f523c92a4e136807323e6) (ReplayFast.packedGroup 6 0x151429e854b17d2312463c8c65236a3fba3d8d2df070e0df415688a50f621f4438587890cfa43048bf810f16051f4661d810f16111ec66fb810f15fd1eb60728a968e1700b42e981f887f703945cd86990b5211fc96c803107f51a6655180810bf316a401892d887f72ab45588abb15562a7c2139188868b06ec0e0930e83672e6c3508ba881cb2e6c0df81c100de06cc1fd834501ca230423f801715ae019460840e5973603941fd84250f620fec1a292ed0e162e0c2fc82910d311c2e5ec843317b91a665cd83fb068a17e41c3837d055a2e0c072806f118211fc86a85a915ae0114452812300c61c2c3ce874f0d32006c00e8ac88e1743048bf843317b11a66645843325e62d7a2fccc65086631e21a2cb83036603945cd838706fa4bbc1a285a900ce0aac3d692df06fa0e1c155806f02462b5c4544345836606fc0e0834500ce005a1a2cb9b03664bbc072838706fa0aac3d683fb084a03948e381b325de2e0c96f837d070e0aac1fd8425173611fc1c19307262a42541a28b91087e2d6c628832d13a10fee1fd85f9171918661c3837d20610fee0d981c1037e005c30c80e5173611fc0d992ef17060e1c1be804500d6019c3eb82ab0f5a4b7c34c827d0476202401080730e961d247e0867d07f60ff43e884ad0b4e1c2c10a8bf490132d6c5ea8c49183617dc82c47d180420ff42d385cf042a2fb23d6c605210d1a663eb86990f5a30ec8bf802125a91a665e2869918911eb634787ad218245843cc47ad975a2f5434cc01f101118662fc8b83036616a456b8619008a315c977806b00ce2bda30cd0330b522b5c5c181b317360394037838706fa1a6430c92ef00ce0aac09188a325ca4b7a30cc5a9008a2b5c2fc8b8301ca2e6c56d87b1003601cc3a687f10c311a6681985a9008a2b5c2fc8b8301ca2e6c2288adb003601cc3a687f1135e186698c8c648bf32e0c0728b9b009a186400d801d0d322b5c8ea8ac915be435457180770e921d3481a87f10bf22bcc30193190f591a665cd8b510c33225430c804d170606cc07287d104621a643eb80730e9240d4563804d00e61d2c7e08b9b208e17d423f91c318911a660df81c10d311f46026838706fa06f41568a8f01fa040c03987490cfa1f42547ca8f208e1f5e08b87d6912b03944d78b9a8c332e6c07289af009a2b5c0398749206a19f45c180e50c32225482385a70bea2bac8f98231158d2a3e2fa85fd17d122562068b7125be47d23e8cb9d21822dfa3c3cb9b0376070406b826304fa2ebc2e984b187fa3ee40fc41b39706002c2d48039006e00ec00c80e503661f4444a84b1159a08d4569804d15aa1e1c547807511021d2481a8ac6951f31245478b088f0f002c2d4803700322d143c3913e95ab30b45838a8f8bea2a3a440c881215a1e42569cc3716762edc5868c1f0ba6042c8fe4acd83662254258800b00323ec40818b8d227e2e7244ac0e50fa2181c8708b9a8fa31f440d98b9b01ca26bc00585a900762f545ec842d00322fa444a85f516062a3e08590468fa306cc5cd80e5096226bc3e8480d8bfa3a223e8c20f0032002c44a87d1161a462458e47d18096042c03987490cfa40d4860906118c912c600585a9007623020d9c00b0b5203940d990d90096181401c8037007600640058b9b0baa4c5425887d116522cfc08b880980e61d2c7e091c28fa300ec98a804b0032449c3a587491f8219f486083fd00722e6c2d385d3042a2f143b2c289210d12c698a804b17362cdc5da8c3b022e449c27c91e30e923124626867d0c6e16f43578c510bf6202496b8b0883672dfc0d980e5001616a401c803700761d942588117046a1f42258c0e5001616a401c81b316fe1d9401d8019101a08d454780770e963f047f684b1183642dc5d844b1801616a401d80370072152c29e84cb00322b342588bb4959b2e6c44091e5238a098c6268c550e171a843854a8f987e2eec61388c98ba647f2440c5d3235d203600585a9006e2c9a3e8cc3b167e37dc611919718dd1d9600590d88367002c88780e5973603940d98b970896111456a42798072005a0d9cb9701ca2e6c0d9827900422b5213cc0e503662b4c0d987d104f22034022806718021d945ee480d84f206cc5ee804b180217c496b87659622042c96a880c8c77042c039427983661f443b28881020601b431d882d0e9e01d47d88278910301b49758c010faf042c58847879662042c57a47658fa203940d98b9b16ce2b9c036807304f24bac31dcc79223a2e0a13cc047162106ce3e880e511922204005803b006e00e40d9827917061a5c31d92eb0f0e1714573911d226a2f145a285ed23fa329c6168765223a35dc3eb8ca31fd62f2a3c3cbb50b8e31242f58ae70c3918ee34b800b007609e401c803717361e1c5da8b371612171c02380730e961d3c7f6882d03f6187417a85ed0bd63134628863b18911e1e0058279205a1d963f0875100ed18ee31b86af0bba416a13cc1bd0206045c0869069160906ce440800b0366040c08b810d0f0d06ce03b80e5110200e401b803b11921f44056874f105a2b3413c804b036509e63a7882d0e963f045cd8bcf17aa2a3c59686970c6e182c6bb913517da17b42ee8bf10d5e16f20d9c5c70e963fb40fd900307321d3c41687490cfa06cc8f5863b227a1a2c12782790ec92b365da8baf175a171434b85f10c39)) (q (ReplayFast.packedGroup 6 0xa6470f5081852239ca83cc6270b792d162b68b44a0c3219c55650598c061bca255c4ab0aa1413e2bf83cd155a05c46374fef87923fba17ec2fd071940ce09d81aca0630f9c3d6502f806209fa7acc25705563eac06c86691eb24b3a812c05f1fa5405602f917c9fdf19ac5ce8f599eb249aa18bc2cf062d3fae2be8afe841719641054fe18e4e38927d8c3970e093e2637c8baa9efb08bc1554e898e563892743c72b07621a62741c15d0629371e37086690e3135de32f82829acf08141874ca7840a0c52651c6d117191c4632d87109937016c03181a8991706740f44c7f96d621ba63cc18308321412639cac718df3d640ee4c6b958e481c0ee4c65a3a2317e29b85470915315e3bb82c318ab1f3c1f14c3b878230ea628d26b1fc24b3a626cba917563dfa624cfa10f5930fe29a924e8aa7154c7bb4b9d8b022e7261dc85510c230de5558b6a985b05ec8a941cf81aa073a611c2bd1845309e0ba923c984703f46bd4c1f8abe1c1a60dc3c903bd305e0df82db1ef92ff62af83a317fa071a608c523035d303628581ae97b303d45ec4c0782be4a92600c0df07922d8a5fecfa11ee52fe60f580a1172d2fd636a8312829f053c0af8016966318bc5984bf19f1a0f8a5c8c56917212fb67ae83e2970718bc5c14be98806121a5f1c3af20f12f767ae81de97b303cc00b4bd58296005a5e7c2dd0d712f2e16d8016978b3df416e85bc977715a42018b5109912ede05480a109092ed601c9084976340946a88e17021235ea5d7c1131aa12eb616e838c973b037c0ef41d982e2076237bc5b50b621bda5cbc1e903d6018c07d4b918806120a5c6c4030a52133a5c4c2bd1ff12e0e10d809704912dfe12d863c96e30eec7c74b6b8faa0f825b3c529251d2d8e2bf81de96bf0f5c1c64b5b83fe1ec41874b5582e215fc0ee4b518a8e120a5a2c3ad02c203540eb4b3f84ba1f5a59dc2070b792cde16c917a9663025c30c420b875a082c596c25705012ca633986750b792c9e01491e29643014480a4b1d8be2470258bc39725852c4621b92fa961b10dc6b34b098aca4942583c5d323392c162f791b8960710f474347b9887a1ee257fc3cb24a520262bb8808896301b42584afb8b864bf257bc5d925d1226e15e889a856702041594af5803a4bca579c581243d2bbe1d7923695d70eb491a448d889a12320dcc05121a504ce0dc8132958f16045634aad878e2ab23d6c3a30f592b9601691c295c701648fa4adf8ab6496256dc02b1aed283e01f8a0e95af01ac8e9405780ae42c256ac3d320dd2b4e1d481d28a9717842a5485380da214a567c04121112b261e68f5b1eae2b22566c3d325592b262c08ac703ba1b840b38502958f0f3438a4ac58746157c3bb8f5f038e48bc7b94abb8762057436883129563086c83f4aad8afa484a555c5811eb63d5c0ee83290e292a8e2bc858e953f0ecc9204a9b843e19d47d54a97819a4a52549c5770ab2163a547cae515c615424f3c36f050126be1d781d292cf026c460c023188522562c287210b4122462c7880da0121c52404c50d1f111f5e1ea92048fa305f41eb833a8f630e041b881ff05011eb62af81c88f0f15c40ea46998cca1c4230cc1ff049517e63758a648a9700e413e820c8a8b11dc23d85508a7b00842e2883e8963184c2118587210207a2230c01f0b8e20fa22ec04b22790fee22f910886fb06fc0e08278850f0c94143434580c60642072c063020101160728a97008a4c4c0df81c1010b01ec00b4045a6264b640418045010216a2022d313010a2e6c0dd85450a96070406b87b108fe098c1a292d9008a018402f805b00ba140428b837d158a1804301853d261a279a1bec1c10376035c1318b9b0f6211841c18698868b2e6c989847f06fa0d1496c43838ba612c21a2d313173607040dd80d70ca6098c3d88345010a0114030805f00b62b1430c853d08c10df65cd9313068a07040dd80d70cc618c2042c7ad010a01842fc41b3834a090a042c0e5152e4c4c96c9313036602145cd83750706017c02d837d08ba2f6462b8b0d22420a3c34b810f0f320fec3d78a9b059a177c85a903908fe098c54984c1041a08e4189445d80b62bec04281b306fa017c02e804526262e6c0dd81c108ba0fec03e8ad7021e11fc06b87b11876098c6fb85c5096111765cd842b086230ec5ee8b630bbe40e423f912109822b7c3cb9169167d0fee03e88c686fb0df402f838700b60aac0de8bfd18022c1421889e112ce01f406f88c6836706cc5cb4085836606fc0e08425010a1eb422e931307f6301c62f801700be016c5f18f83162d0fee3c383fb0fa11ec60dd81c10f611f465cd81bb038240cc3d8c27d01ad1e1e819842517360e1c0dd854506fa152c0e083fb01ae098c329846125b2011402f805b00ba14f415593090a12145c2e384b10d3330dc5ea8f831611153e02c880c896300b42584461975e2fe40168786810b039454b8461010a16a2230cb9b00620d141fdc07f25b106ce07281b308c22a5a0d9cb9b0baa06cc92a81b31736175481781b301ca0e1c1be82ad0d320fec3d6805b25be153c3d8807d15ae0e1c1ba8891047a09fa3d8cad706ea0df4131807d047e2b3a2a7c3fb00161eb40dd81c10a9e098c03e80d68a9f2e6c1fd800b01ca1a6402287ad08fe016c03e853d8a7a2e6c0dd81c101ae09f43d8453d8a9e) (ReplayFast.packedGroup 6 0x4d1e2ec9346a61f037c98748918af60f344484c1b81be306a9abc06b08414cae008800b01ad476e30985bc997f15ec3ba87771eb620440ef810f0b2132e68ed932b1972045c6c0494d929a4d5c08b8cbea6af25346cf5355873e071a98dd31b10d920364068590a6a715e41e0901aa6a315cc389534f878240324d5c3a3135505462518150a69b128c0c8506b85ba41aa9a5c4451de12cee0de8b3aa69319748e7414f829e0f929a3c03b08154d161ca81c8a6870e5c89351a3a3a2121a482c4a7234523de48288f7057a23c2482c2c3057224129a0c18521114cfe2ec840a949b155c2aa8a4c86670f1c19950718dd62942199d07106654cf61ca839312014cee4ba850d12f14ce61d892bb0e2533462bc8890975f33445d753378ade120a99ac167253d4bae1af815d25d54cce1028042a66314448b2532f8196005a0a8c2db02a1468e16d91a2a65b0efc1f1532ba3b6042c0878cd8a6531b4c188506b8d9641aa49ac5570ab2155449a5327812a049a5eac03717a94c967808f19087234aa6abc1590085352e1ca8393072e240a658cd4b19624c946ab512f833e06648975325820a3362658c109021a32c26a5cd811a96044c65c51db9af6476c70b529f8af64a7c0ee48898aee163a143c055050d2216442888899a333446ab811119b1334608a811719612ebe70b8baf19a14c369868a50a64705fc2918500a643018c0329088a63f2f2c1c6531d80c2049a705c293051e382a98dc7cb0b21195e32b88d6a63316248c2494d8216043c69548899286253415c88888dab16e42d886d49ef3018c02d81ac954f0e5c7bc8fb0910f07fc5534787819a1e1a442c88712820af44424887856e0b0c44353178af60efc98ac5911fb2077a989ca4b0a2628f2987c3c925cd4c362868a4aa54315ec1df92a097eb0c4c3578b5f96be2fd2009c0130016059296bc091024d307e1d187771ebe1eb460f80ad25ad4c2e7ce8706a6130b448965307830208941a048818bca1b5a3c5c02111010d1603a878b03f10986567820d0bc2120a07bc0f7068900360068260a60b06640f45303801a002c07c40f7802a004c07b52ff8486090404b8630a41f0d7c102808d048107461cd855d241d054e2b8815303a10a8e0bb82a29ed73dac55652fb82e241ca97cc18300b606ba0e7c3b3039d481e1d383d1240d1c661e38718973b0f2c5ce50bb8b0e42ea909c3d52425074606881d0a5e70e5c38346b58c1e1ad2976c781225b093c1cc873e8e130e743844c7387aa086c1e68581156231cc19e4679907a18dc33c429b8f021e0c39f87a9059e44b414d52d584024b52975c5290b2947f61da838c9ef747f47bd52e9833607a2972c5e30db541e63159078a5bf005400980faa5b73f4484184cca5af18fc14152d581a609fa967c2e106794b0e10d83d51eb10bde16882f6a54b086c1ea8faaa2ff0f048bf46b989521ae2947d2ad0de9497e7128d8d021e397a92cc6ff05c60e32628cf5b1eae314238cc57d0e311a661da8698a4a747d47d08ade96d70dac5b552518402034c14146798b6219e27ccc3a707a63e62927c2df067d1c3632d870c856b3d6c7ab91c324d6036415a5241812e06b2424c4370bfa212291bc37323a90ad633482b4a46b1abc379522f8c0a16f28a7c62f080614a4235418f87ae063a86ec037229e43728abc6af256e1bca73fc0591cfe2b8a1aac3d504360d54917878510da2b1c93586e10cd2455a917c355079a16048e181dd01b2059c900d2010fad487e156835924030e04558436b87464802151c2df1561029e15180a685cf03643eb427586d60b9c13a5073878e1bac8398aac9fab17747ea521d844a0aaa909cf5b1eae2f8c1c08c50a40f095c7cf88670f023142902d1b50a8e407a900c7771ebe3dec1798f72a3fb0bd47b951f5873615740a281c685f3157c0a282f8a3e71f3c8f8c3bb07c13e7e1d1855f0eee3d7c7cf4c51879a31425aac3c516a947ae2d886d69f3f1eb47cf8706a3cb1ddc0e351e3a27a1caa541c039006e0c3a51bca370dd62a0a8edc10d19a109de1c98276a3ab0ac4156806520d1474e2c083cd03b9473e1d886d10ad61c4a555c3cd1555470e1e692ce891715a4245854709a147061d29062a37b0974062915ea37719a406c82aea373146c24f91b588063f428d7c5dd0ccd467603482aea2ff31fc38b517da4d60f342c0921ca2f7016c83451698bc2199a8b0c21f055d1c663758718a0a71c048295153893e146c2b48403099116de2db8666849b3d5c126866924d509361e281b71eb63d5c967832b01b21f0412682b086570f1c2c08ac7065607725d6c6ff17593fce2b48ff284c3002c07d40a7814e0982603c571075e301a89fc7772539359e253855082bf0ebc0af8d6698d70e4c1f14be38b020f347ad8f5718d52d7e18785e506252cee16c8b5e82c305845f1831505ba2cea115c2430496017c115513d8ade196c38951398ade1c4a896c20f0679329e0ac8ca6a24f0f041f1510f8c0e08aa87fc03b21093de67bc83e2a1f33aec0059084831f161c0c781ec8e671ccc03a50e387a60d6a870c72b0ff143667c683e0a1a7016c02f82aaa1a3060492f4c738dc2059c63950b78e3a1c42858c3a31ef542b639183f298df0f342c08c6f24d53d661e68f58a1130b6419d5031815a40c2843c8551eae2ab2703ce071af6)))) (q (q (q (ReplayFast.packedGroup 6 0x13c46654213852e1094264910d00ba105411c822f15b620bc34189d517c217c48a5821293ab11045c5482f884a2754220914b105d27561c2837f067a10945f08c05185232441938a390d1a4534646482f87120dfc1568385067a314c5eb8c1d17f6312c193868d05222752109cbe1180a30a46488c8d18820c9c14885c5105e084a56dc38506fe08bc11c8297084a1324886833d071244d430582ad15b62f846028c29192227bc6464adb845e132489a860b052e109411c910d082a111c56d4af9938a27dc15b8a5495b70e241bf82ad070a0cf46408c0317be309463d89ef864e273e14889d689930a5c26484149097212c218843d1871212e62c842b187920862188c708993066c26484fd886a2e52264cc5d088e3162261c5c318f9105611e8b98852f08e4117823d06fe0e1414b867d082a30ac5f28c0909fa2db42648c6109860d0c22b8c9d067a273c9ab44c9882a08f414b867d045e2f94604903500b22b8c86b905f21820a2418d91ad09aa431c64b44c3847a08bc11c84151812212c14b867d18562f9427e8b6d0e020e242a6838b0a860dfc29d84c3055a325c2fb82910426132419386b51939132664b8c45190e302429d85490bc217946498c99099212bc34486a313dd13f6380805521ea0c9486085e9042237ec64b4415852e40d433e8239045e1c041bf8385170a20844148fc1082a0cec80385f122422b6c27e86ff0a8615245ac8af916d2016c5e88b7916de2d8428080590df643043048b7296df1c042a6838b0a8614ec30786b5226a17842f28b5d16de37fc5ba4bd196d2150c2a486e1064e43cc281821316c20a448668b7295b744842f88adb16b22be45e88b79064e435c1098b610522115c8f48b7297a30d0c5b0805915c6417c860828909aa431c5b94adb8be21c0427ec05521ea42cc10a90c1185e30cc1449144882b08bc11c8b85104220a47e084150bd217c456d4415852e2e1433e86ff17a2401c10b831b235a105430784fd0df5105681a867d2182085c18d821505121bd438084d5082a4e7a8d6c239170e0a5c33e8079174d401e1178b8095b708bc38086ff226a16f45eb85e517de2b6c0c98b2e97a32f4480391aca73f451463351ad845e2e3c02c8b8097a308bc11c8bd1235a2e02261c37f0472130c11e87010dfe0ddc2a1853b0c1619dc2de85e10d4e0fac9cac59d0df146b65c38327174d42e6305868097a3025c1178239070a0dfc19e8a268987115c8d64297847208bc11e86fd0fb2209c9ca8c0917a22fdc2f89131182617949cf8c19052e301485a8bfb1f8e171425683ff098600ac59942978be244c46098701052e2fec31090b90c12303c3458c02a73f17c48988c130c42187c2e28bfb226a42d46028c0321e64e663458bff0c16303a9cac23d045e08e4413882117314e4e2d886f0a28b182434051358e021bfc2f385bc9bff172425783f89bf70a2434049cf97ca0c9c1c4837f0c160ab464b8291012e273a425cbe518561c041c4854d0dfe0e2c2a1837f0a760e142f384530d6a16f464e833d0c160c9c1568c970522273a410c7010dfe208442585e70b7a182c9c9484b8e021bfc42585bd0bd2182c6fd90051895212e2f085e5109617c45f38bef0d2637fa425c82522623282410d393272a4e749cd8289273e4e644108c39226a1a5c62c48218dfe0164571879d0fd2417c26a88212742212c8a28c52a7431a5c61e482180b2171489a8b0510421a0c8558c80a73f308460e85c5160a30929cec5ef0be22f6a9cdc6210d0603fa9cccbdb20a22f5a9cac7010dfe179c2de85e90c124e54310869717bd4e569ca93990c421a5c64090f318b14e66310869718494e569ca8059273230a461990b515f630c29ccd131273231c4648869710954e6685a8cab10964e5e34b8c7ca72b317489890b518d14e4e802910718f52c565f08c0522422c529c8c5c50b86313a387c3ab0e1d4e3e02c8366a71b09bc0fc538b80a20a3c1b350518b8a10ac84543678be2414214fc3bd057e0f8c1b3829ea71319ac8065315892a037c98a53878cbe1a929c2c3bf0af6406a9c1c3a10c8e2dda98ac57b0aae4c529c0c7cf0fa64dfe3bb8f5f0f961ef64288f728d8b16141e981e883fb174c0fe434584de0d122d6c5ad0d891e563de90d685971e54165537d819a121a88dc01b22354dee00f8072a6f3012c039505f8bfa417a9bbc2f11df14dd65f88f48a4ff0f042be927f26854c6e98d925aa6e70dbc1b8910d10a60cea9b8c57b0b224024563536f8a8e14e4264480d8af220329b6c569099107f60fe8400a6d7033c1414fb99f721002387c71f0e1d3d862b085191ec14da685890df03b94d9e1628c6aa4570b641a9922aa6cb0e9c8bb5363872e0b14323924718d54d862ac8882a6bf0b141ef50b7875642da83ac60508351946328863c8d9b19843668712994f093c83a8afe8ffb2b7c36187fc99470e6c0e34c27879633425b3c15d194515b62b68b6697070d645c14b11803e2c424d5c395135507661e281d885470d6415146b986be329a1c3c14d184d0dd617186b8808b0e1c022863f06ea0a129aec01f1bed213602c884c96ef155c5bb49cd878e273286cc39521b149660df9258a01715e4805858ea6af13c49ab4d119a2210f469c535b87421c129acc39f039126ae1cf89aa8bf317e451350d9a1b20722482c14b1209) (ReplayFast.packedGroup 6 0x18560299142804f009c1fe45e18dfe184419b86f2882719ac52e4411a07e2acc21c8c588433043c45242178a9a14ec24242138d560cb42d7879f0431015e10b8057084a3f7435a40578d6a015c10982170462184c20885e11732185420986fb1815104e341870108251bee38086830d0a19dc60746158c2a1882209c6930d1a19dc64f40579716015c20982168d6b015c5c7461b804240b2209c5e7171e104638086ff23b5084e1098a9880af084c54c8057042e08c45cc4297a086104202bc2170e021bfc21c80570bce416c14b862107da300c8028c7a87db1a5c3458c0e852f10e42f7804d0826209a02bc43900ae0084403905080af0fb46278bfb087217bc026829700ae42f214bc7eb0fd21d4441680752002209400e8ad9188e2ce4186854a80af13541f68c4f0bca085c5fd84390bde013402b8b5d0986314c8748c410c362b6414b882d0e9e01d400e819716710a5e38086fd104a18846238683052d186e21c86ff00360444800907b0e9e311c41690052602312a261c6ff0c220ce437d405789aa1bfc02b830518a50fb65c583ed0872409a246c6ff06090fb621c85ef177d0c1630886f0842f2e04109821715310a5e13e9168842f0fb42468439042e19f44138297060a130c88c8c1289870a5c1f682170cfa209c2468439060a0fb484586210b864e5a246c2170cfa209c3ce874f07da17c414b83050c3644d4246804b0b82170c2618c131942112c88d884c891b1234225861d0d2e4e62246cc0318b2182c2468c7a8c370a5c18282170cfa209c3cb8fc107da4e4430d844b088a30f230dc5f10c3a409c9d08bfa891b1a3430d421780960fb410b8425089610e46019121218231ec62c91e91625085e14b86ff0dfa273c1f68217091a1ad4025829707da085c5c2882d0e9e446c41390c1224211741448c4b16162b64050884321662d74031884b1872461c081819500e6007459c484b8e0242e2421cc4b0e02451462946b587da085c2468615a3ce20a2246d3910f450c1637f86fd139d085e10b8b848607019c07d421780960fb42f88297047643042468c7b0d2e045c10b8305060632945a385c3003a182630e911726f1085e02590c10bce17c410b831b0e0215341c585430a76182465486b518ce01dc3a49035214e417a304c04b2182448458f91350dfe1bf437090b30c2a2dcc033860915da446c3a7882d15f6212a304c04b0a96028464f8ff5163a04d44168b470e9e0074039448d87da44d422e828900960a5c37f86fd0c12275488d89fd091a210c57d8a311466152c4408af094671bfc37e8881194128c61828ca1109b11fc578448d87da0a5c2f8804b042e44d4304884d08ba0a244ea89fd21660c6c413903520be123426a83ed052e28cc518819d162928ce8fc8b649463084c2a1837f220601dc0818bf9175d27f68fc8c8093ab1d3c416939a909b44d4304860b22421bfc37e8b0f18da3164859811716c221343a7882d15f631a44e7c30511012136031804b223601cc56e801d014247dc59e448d8be2449424690e916f206545a5484b91023292421c693163910563448c8487db0a5c11d8b98852f0a5c1098248852f212c426829706ee150c1bf83850a92176c4e788430c4e180c3148601067a27544fe84ff082a0fb44f786ff06ee1bf41c2851d032e2d7a4fec415144e29943758cae93df3d9451e49d5870a0dfc19e85db139e27bc4ea8c6c93df10cc20a8c829097212c4268213156e176c27e8aa1154a0e241bf83850c06180419e8ac3055a27bc55e49cf8e021bfc917484d909a307489a884b1856189c20a8c34909b084c124821315522134610842d17a6176c5fb84fd0c024624617484d8e021bfc4258c2b0bb648ba425c2130c2e0922193c5c125ed0a5e1c2837f0676084c1c485430a92092414b884b0c4e180430282ad0a120c9c6198bf318322de46548325139d0c9e1bf83850676213419389d587120dfc1568bff17b627bc633432787120dfc156832716a62fac19484e513ae19ac5184327864e27545b989d705222d5a4eac32709ca28ca426c38906fe0ab41c2833b17ee2f4c5ac8c21185e0cb42728b689097084c12488438bb613f638086ff0b7910561bb837f0dfa0d0e1f58724852f1bfc82c4213845e08e414b8425082a084c27e920906851e6e4ea8c41087a31c21a1c343070a0dfc19d85430a92140437a4343884a0d0c3cd91d1070a0dfc19d851d0de91e6e1c2837f06761e6c2158b5d17ae30741928bfb17ae0e2437f837f10c60ab44e78c4a8f374e741c2837f067630845ff8bdb16c230e487385c50cfa209c30d86ff0d1a218c63344fd8426105414b8425047208bc56d84fd1096150c2a4850923a242d425684c10f3630cc5f98b7916964284655479b86ee0e14189939d06fe0cec3cd8bd316b2308459a8c31025a21323cdd39d0f362d4c5ed8b2f17de0ca427282f313f91e6e193879b16ea2c945b085c305e61aac42190d68f37439c3cd87f3146a139463490a1167928d619386fd213e28d44fe86ed0d7e2d2227ec5430a9214241c2837f067613f462e8c2117b62d84636832509c228ca56dc213052e10942a1854915b6140c8b34b698522274a56dc213082a0a5c11c822f17262e145c38ba7169a2e0421e86970bda439c5c5867d216a209c8ae8ba0899314848b34213852e10942648213105f)) (q (ReplayFast.packedGroup 6 0x2f241798b2a871340ec17882f516690e0e4b688e712a608669298968842f015c5e682ef1695067e025937a80fb13fc5324053970a2eac37f854306fe14ec37e8549042e104401a80530bbe49240cf81a50b3a133436b835b0df1014e208807d0466014a03ec54306fe4c12029c21913c2085c5be838307120dfc0298289055a0aac33480d923d201f433c826f1926318c5f385c70d2e4e3a03ed17d1289014e4f0821708222df403e82190706117433385c107da014c1478f83130e09bc6314053821e2f945ed869700a61f921f6c41f0bc2182c35183ed08262faa333cb1b04de26b203ec21913c210445be805f00b601f457e85c1021e231a2e0cc7518ee2f7c2e38693271508664f0821708220e0c1c4837f0b82017c030805b0d6a0aac03d8667051e262410c86788ccf1e6c58c45c19756278420885c10ccd1e6e5898431161d1ad65f28bdb08622f7a333c1a5146117061c486ff06ee150c1bf853b0a9206640d2859d173208cc33385c105560fb488a850310c645dc37c466797be111c5f045e198ea324c34a826f17ca0e241bf8b1905560a3c4c6914b0d450fb635183ed13d215342a1853b0a920a3c96e45c187120dfc8f482ad08bb170422e43ed87da1a4c63b45c18a860dfc08e8c808823085c1c189e11756015c2f086b50cce10446fb885917822f0c54e8bb9089626c42e08b050d46209c12290350c2a1e6c58044119522104455b8829104e3fb481a90030002007c8a18aae956f441c63b8c590d262ace2f78ad8952331d46498ab718c2045c2e6843315b5199e35a83830e021bf42ef847f0cce1a745488c75156e2ba46308c95192d2a4620889ac8d6b0e0c02b87010dfa1ad42ef847f0cce1a0c34e8a911bee2a745dc8ad1192a2f1a548c26d15d22b845488add022e475a35ac0570cf21ad408b8ab31786324c5918c6295671ad408b805704de2f045dc844b0b822b9c582479b8e02183415386808d6b015c54e826f157117864f085e08cf3300c63b45e19fba3e1a22ec54d0a7612221c1c05707120ddc13f847f1861085e4f08b9909062eac02b8abd1bee30f410b8c7b0bd61a348c68c3d0f3611140d28ab2842f30f402b8df70e021bf434e8217156611141c182630cf246bc1448c7d15ca1f647e0867d105211742f04383888a015c1c18df68bc32bec2f042178d6a085a55ec4831756153429d8b8b157a2e7c34e84850d6b3e3435a8031070a1524050912e9f1b016c35a4b9f973e2df42f5843d18a71a5c8c64abd975627842418b8b087a1a5c3808f871f1a314c8a48abc98a7015c6298a9c9f1b3e345bec05716f93e3608b89e11f0e1a5c8eb8fdd171d3e1e02b824499034c1475d44838a76153424145e1990217845ef4f65895a1b627aec6930b9600b413792cc882b09bc20a49e197561bf47ae83610e49104e20989e09ebb1c0437f90789c57180c3784e07820e381a65fc3bf072a15640e48777197e3152705cb891eba2e72541c2c9092a406a022c3d504ae0b647bf8c1703820114541801726424872703c26d208937fe37e87249bf703049974ddd819243222d4c47f25ca1c4a1bec37d0b51373e1a3921299b713947224cd3858631aa657c2d70f8132ae1eb817d06a646fa654c665239d329e3958698994b156455190171931328624a852e972b3d6c7ab8f47172a496a64fc3972121327695090910526402a5b9c579091e2dcc57f4c99872a2c923c5c04d0f1532461d181ca990703646414c8d89ca3852197c2c107960cba1a7c3cf069d321e1e59388990b0f447d54c839c16381a1a7c34f237d31c689f881098cf0f2c6534c538bd64632627c7410e0d300e02b8df704de300a618c3891861312e1ab90a89893068c1f94711876e1c6c3884c4786ae3e6a622d30b24d5310e056812498730efc9b3446188c2381261ac3bd07c530c602b8280985f0e7c13881c89857015c1c48377050130961df83951f0d30762ac83952709306680b83e098273f642c644d18ad21342607c56b0e3a19749384c0b8cba2cb2604c71d0ff12fee1db81d697ef15c493e4bf39c4e334c21c8e2a97df10b466e4bd786ba0fca5eac58726452bae04981b08f631ec45754bd39f1a071a5e8c2d9069e0f3c19d4bbf8796402a5d0cfc115c92e560b386e10a092e064088f5f15bd2de62bc925a96e740242c54b6f946a373a576caed1d5d2db6341863090770f4481e475f90761d7c0734b698b9a4e325b2c3d925592d8629a83e496bf17dc87a41fd805a07f25aece371c8a10b466d4b598ac641b25abc50b0b1d2c7e58f90b096a70d4c9a0436385920d8a5a3c3c926292ce61ec81e8965f04ec8584b2587820f8258fcfa122512c7635d813b17f92c560568b0b989244a2578c4b508010d162e6834495db3b0c2728ddc958701245614adb809a007c82a4ad98b8e1872561c01f00e92a96368922a95430e8432385570e0d2a66910928e804f172c0134a319462398472984311c8928d651a8dcb09c2393a51ac4df09ba374a519c12d188528c65188e55086a390a518c447085e391a4fec5610b3927561f983eb07561c8a4e7c5c716090ffe01683fe8e1f15943874881a24a2d62426c3a31f1e44a2425c45322cd210e23f86a2904b2f5409c47eb809610523cfc06320d118262f881170d2e182237dc29108b91ad6380838906fe19dc07f860d0555) (ReplayFast.packedGroup 6 0x171c5828ab5104e46cc6b047d99f06362c4d88d6123661e243ec8ae51c7e117c23f8e71047e17345b4826f1c6200a40fb8dbb05e2131c73b49b1a31239cc2fe805903de02b455f826d1c7e117c5b68b930f1219f410a828911f20a0c4d8869f1cf52e4e012860116d247347388e770d363db25b6c5fd156a39b43008abf1c7e17645b64ab58d2e2ad25c7d1091726066c732823f03262e3c7184b939c9e08fc6e98e3110062e843cb4b8fa32e36ea5c5c1ef041e0fec73685c71072090c0cc80551ba52e1e08b819f20ae2d3a5c2c3b726a12dfe0a2822296fb14840d091790de12dd61ca901895e30e5c3c08f5b1ebe1f3440792f307c61a542c841cd839a43721f6c57107d9231e28e88c6805700ac5784b5d8096446a193c5eb064d2d3e02590c08e03161c3804aa587622a9230ac4310c291b362b786cc969b16040ed4b4b8ca62dfa5a4c4d52661053e1d7814e84eb0d9413a4b43877e334a5a0cc190b1d2cf61da866524452cd60678d7696671bf48fe49e7872a279a4b4c96925a12cae8e1829324d52c8e012902b03f12c6e16892fa9603320c5804b198a56168a589c395077e15ec60e83e302122f723b1c5790ec52c3e1da8c0a960f156435a4b019af2361c1488d7a865f15e41974afd872a4dd257dcd811c120a6472c4aed8b06495a574c56324f52b9e05681d0908b0d4442249698f9a3d6c7ab8adc92cf27f42b0921084e7259c6ae827312d2353a570c5571f612b768e191bb24d52b462bd855907c243643e680ad1eb64a2c0ef4ac18af21c5a55ec557154d2ade2b98bfa955f15ec60d4aa9897643aa54eca3515d92a4638b86870b212a3e73e8ea704da35aa187c30f16b929962b1922c940f059c83949fb8eee3d7c1b58f7b1be1279e1a48c1f23e5278632f8488930f059c8e943dd8e7e0f724b4c26f1aa10ad615a87cc92cf09cc6fe826d1c3909ce13982711bdd25161b7833a918f1b448d248818c0a447a42cc8c7109f124424788d0908b086c7fd48218cca1c8a3fec49512dd1f965ec82b08ebf44140ee40118022002c3af47db877e0af45f68c1a8ca30f64837425f84be19423cdc511092214ba3b7c3d901e207923afc585185a03b40f346f98752159c6eb86f907c91d062bb84c28e03129c0c385028df31b142a68ad48dbb0e5c92383e28d6b0e540598c5726b119e62bc85550e822b7a31dd137097118463af86708bdb0e545e98c988bd30b0c9a145e18eee3d7c8588f850e0913161e08cd0811f47143558789108a1bb2041c08f0106005a0f1c0f703c6450426245ad804210fc02587da8a9b028401b8f628a9307ac1b781d48a7715942c283b707ca375c960906f03d202847b144ff84ae279c7d544fb808e18ea27bc06708390b5e890905723fd043672e8d8b021a3392098c131063e0b5c3b78172898715542c7441190ce21b43bb878503be0ffe85889670f590fb620280d109090e262b185a0870b10741c1c4fb09ee15121bfc06122a10dde2e185ad22610d0e086904686231a5c08b91d8861f0c3c66b842919a90c3e22184371c6501f62ab8579189d014e2f0807d0686185c0298057049501f65d5805300fa0d0c02b83770a860dfc29d86fd070a0c441f586f903420c3c1f285270a42066c24681e9169a0cfc8b2838286233f745c784311725088e24e82178ab61ff203ec5e11fba178420882170a92153402b85430a76413411186b506221b8403e43118bc2085c2a480570a861bfc4278bcc8447015c26a84dd09be2f342618b4e842f014c1a185e107fe1ad402b87010dfe0ddc2a183850a92171c18885e3098e16f418785e90c22187c27f88291fda085c50381fb044600a44fd86eb1695085e1a185c700a6178435a86ff0e020ffc18885e30b7a131c3088411042e0e2426e90c4871330841778b3c842f085c619431180a60d0c2e384110d6a0c441f683890bde422c413882d206a1d3c8928b8705e22c445ba819315810c4602b838506ee014c18886b5141510461ff86b50686014c02b854d0a8614ec2a48bbd1852171c3cd8c5d211620a47f690291682131c6478411238a07dc0128a8f08fe19e21ffc6b50bc20d0c02985ed18823f7402b8bbd0b8e1bfc37e8c5d160e422c172841110523f047f683ff0e1612b436e85dd0cf332241378c048bdb1ad42f0834300a61e6c5be8b8b0bda30842f785c70a7a422c89d8aa9104e2cd40c99035110117b62e386ff0a8615248fd85ed104214f463487e5005a171c37f86fd1f823fb41ff870b03f612b417286dd0bba19e463148218b8e1bf45578ac1160e422c17288291f823d941ff45ed8bda2e3a3f2c82925fa213c63645eda32e47ec2e386ff0a761bf42a485ef160e422c1728829104e3f0481a83ff224a12b43f28b4908ba1b742ee85ec8fcb064c5a6479b9fba17822f6cb4316662d2c2f68f5c8d6b0d0c2f086b51fba208462e46b5886a111c7ee8c588cf309bc5ff46679f3a2b1a2f0c05300ae0d0c30b82428b830d248f84483a412140222ec6d92106132a208cc2905e2323a1f6cc6905e230821a1cb9907da1bf45d5805306ee0dfc208862b0685104602b87010dfe16f4303824087db2e645d5805306fe0ddc1f583ed06fe1bf45d5805306ee0fac39384110bb200d4293840a88232eac029837f06ee0fac6ff86a109050fb62a1853b27290e2602b83891766))) (q (q (ReplayFast.packedGroup 6 0x131c73b85c3014e078c1368ce5050e380c00f91c51fda20a417f92491ce20c9c73983852116393c036914a85ff0a1c70180a7000a131c73b826d19ca007c8e28fed10521e3c42082f1095a13041bb844d1cc90a1e1368ce503c600142638e770b8600fc8e884ad09823f747328e4f089a17bc3f1883f1ba6006c0a6815d00d2358400b80c7159d09b60f1826d045e380a136c26d1cca078c0538005098e39dc2e18287000a131c73b82f1238a07dc0128d6108fe174c71142879fda20a440a834284db00142638e77014e170c01f84c123a249247118e031ce21a4c13782f103ee1e347f68831105216ac32541e39c1a00140f184c123a2083e1fd8e0283c739940f184471cb9078e0538617000a131c7068e770b860a1c6e981e3032633920f1c34700de0922053c005098e39dc2e18e31014e380c8e884ad098208e41168e651c463394706844d00961e8c41c8827105620b4739867d100a1d3c8908b5d1b1635848f4854d146a1452053ce3107f638341198ce5003e388c0538005032a374c02491ed068a1a6a053c0470466339421c8342808f0fec7064005800a388a00ecfdd1c1900160028e6d041e393c2f7801d09aa011c73284351cba1a5c20787e92335011e00e826d008e380c2f3851d207100761078e4f000a39b472e8431000a39b4136801d216a39dc2e180471c0608e41178e311c1a0a1c0cd8dd2803b09b404b820f1c9e00147368e65086a17bc13680471c06010400e8d8b1b762e945d391d1095a15a422884cd047238c43f18dd3045e383402c88231ce6029c5678f4d00b6249c5058091027a05040f182891f3639fc4f780990546005a0f1c8cb13c6078c15e93651479029e8e8805b05ca07fc18582ff0f2a029c1c6831b01220aa40f14451808e380c8e8820f1c9e00147368e65086a00746c5826d00b636ec25184bd1fea02846b0904b047239dc71882f3124e282c04881ff119602cc4d9420f84da011c70185e7003a362c0028e6d152a114c2838e731cba083c732844722ce399425684d51fd24012107c5e7041e141a136c26d19c90e162258e5c84db00147368e5d08960c42023c01d1b1600147368dbb0052011c1368e71070a20a47f691df08fe35821c2ce6d070a393c4e78e5c870b06cc7068e6d0c260e142288613054e18dc340426d99ca06cc7068e6d005207bc3498b690f223fb43a7882904da393c309838515b22b0c2f58dd31ce64c448f74385884a0c62136c4391565011e7368a0f1fda20a40d98e0d0b8e39745828e4f0c260dfa00ec0051cda007470185c704da011c67284531c9e397430a90c31609011e1368425003a380c0028e6d008e042c8f683850d35114673985eb0d1a2b621c2c0051cda00747018dbb00522da43c8874f0d2606cc70684fb15ea475c2268dd31c9e2b5c732426d803a380c0028e6d1b7600a413642d796d209bc7d9426d8366383416b8d6104da0d0e7ee8e4e85af171c2d6426d8bde171c23f8e710d264b2c5b4401d800a39b46dd82d7003a3394117826c85af0b5c672822f05ae33940028e6d04db3834890879d0cfa1fa4413826d000a39b45d28ba706fe0184229860b1ce608e41a18327070a39c21a1ce311c1a00147368dbb1ba6428473b90b503550b5e0028e6d05ae10941888e5c85af47fc3a4903505ae38347ee826d9c9e185472e41f588660d0a002c5d91b76001470182311c1a07d4732845b1c4608f4672801d1cba045c27c8e731ac639ea0fac0051c0608f4285823b0361001672e8dbb07f6383471180290bb21144732845b046e339408b82351c620bbc22c84bf081600ec6b0826d03ea1e343c88757000911666dd8ce51cee2c9c02681a708aa393a228c3fb1c1a114411b8ce488a3142c037823503610fee0d98e22841f114c28e84f68367116471f845119ca17f472787991b162a547398e5d07f639b40f7820f03662e2c2238e648f33114467285fd1c9e116471f83fb1cda397434b828f2242381c08787991ac21ebc23f82cd0ba709bc73844599cba174c6c5845119ca17f47278ab51ce647a421284591cda17c46294ab588a233942fe8e4f0bee1a3c55a918d1cda11645c74ab58bfa393c2288ce500c2109421e87931cd9174e2288ce50bfa393c0308e5d0f7243f473645ad84da041c04d8b2288a3114471f85d31cba045c2d64451803e012c2fe8e4f08a239b42e38ab5218244847398d8b23d210943044ab5803e1e5c7f68a0fa3be2da434dcd6108fe39c2228c01f009617f472784510d36283c6c5828f09f61d2c3a48fed0cfa2da410a8e710b4e11fc8d88d60941f17f472791e91cba2e1c739469b8bfa393c22885d90c0a012c34d8d8b23d23974739811708924304732879d141e4d5c3a78dbb15ea374a34dc69b1cca112472e469b821617f472784510bb2181400f8a0f26ae36ec6e98af50e9613e47f68e7321ca2da434d8e708fb310fc72e45fd8bfa1f6467284331cb91f662fe87d91c7e109c72e47d9956a17642fe8425006a102c2568e5d085e39940cd90b521aa374c73b8dbb0ecb00a409687688bfb17f43ec8ce48bfb397400f8ab50bfa01648c481171ce6067c300874b0e923fb433e8b69042a1d947384ab59cda171c55a8b6d19ca007c304c6091cb92db655a87d98fb2397255ace6d086239724d8c67d236644846c547d98bfa3e0c6c587d91cda) (ReplayFast.packedGroup 6 0x1b0c384472f87b206f432f83ad04ae082c8d48bad1856034c5948c170fc91c365ec91bc864f0b0c193454b8a961c12321c3a1079a155c2c8900d101e20447ab8f5f158e4d6c38386ab0be61724321881a81730e5c05c46fb997e2c4c0838115262d0a6e1e681b7173a037c1278af30dc20a6a328c3d90ca207a40ba8bd884f3193c13c469b87820afc7a88afe8cf7158c44a464d8d124d3a325c04f01c218de3bb86368c731aec88546378746157c85881c9025a008c8db432b879a06dc7ad8f5706561f02312c78123a5188616c835118e5187e12b83d51efe3d645d68c2b044e193a30ec55f0eea2154617912886230c449a1461b880a4ad230bc6391f8517be0a980c501a230b42f746158afa45fa306c5730dfa06ec2448551094e0342304c1831f5e034606280d1002d17f6201936f090911465fb80cd0ae2054c0a484508a93093c10a445183aa0dbc2f881e50a9205ec2288c2c8be303b407480168bdf326c0f245eb87b22f640f245d381da062a2e5c5570b1d11462a084508b8b00ec33f45c389c22b1a2d6c5010c1e0c622b6c31b0ad916ae37a80048b4f1594392456d8dea1bac002445b8806116c35d8bbb26de18fc58a901e8a971aec383863f177514f629592568a3f16142b385a08a2b138493f45078a562bb227dc093024113e62398fd689af161c91844c793d2037c4b741ed97b207b21eec3c1049e0e4c1ee427984ae0dc416f828104f23e52260c3d504360ab44b48381068e31ca25fcf5b1eae2caa25ec2bf1839128e20185290ad2055c2b682871bf2128c250864d018a020c312846a88b715a45fe8f730276217c8188df888b30e5c5b88fb088a7019c3f344519bba43b4055440f829237721feca1714fa1b0c54543fb8b8647821c2c39326bd0dde3bd859086d305f495881a701d203b47eb436786d209ac1348bf103910d1632f8fb686871cb472f432787264d4a191ce4b09ba398a188c7d30f961f347ab83c10af2155c5488074861712549534211851e014410842ff8a6e491214bc05521b50a1e5c88547236909f62b7870c84db0e449a9423d8b123f8210ac3cb1ecd083e0d1915883f3033409441f58ace49ea0f1c5850367149c4fe41338b0a423a086c3af0f0d02e62bd87da816f12549c140a78aae489c56f409985a21cfa03ac5570db901ce1018b2c80df147c84d4061849200cc121404780d6108a013c12d009e1cba00ec04f01361cd2002c0471cda001471f801d087a397200ece23004e33940028e3f0042007402388071cd901365b081e8803b013470680471cda001471f911d1ce6183400e8e710c6e0184341806f054e19ea037c0471cda001471f802719ca00846c58b7b09f5018602386211cd9007600e8e65009a38340238e6d000a38fc88e8e730c1a009c67280210b8a1a4c30e85ef1c9e01b472e861b022e1f843a880730092108c2788dd2803b011c0028027003a142c235404d804e33940028e3f0042011c73685c50c11009e72e80271ce2388c0268e0d0366380c01980471cda17c40028e3f0d2e2c0c03787b91ac2393c6c5811d0142152c13e8061210a12040a74027808e39b40268e0d0be2388c0028e3f0b8a1a4c30e938b1052362c7e0805b004e358408e80a11cba40b400090ef06cd01360238e6d1c46397434b80051c7e18844148fc1045e2b94701401d803a388c416874f104e19f403a8e4f000a38fc0268ce50042011c73684fb1b1647a418c8e730c261bec7064075800a38fc0268ce5008e14f4736401d800a38fc0238e6d0b8a422c30f8e4f008e39b42f8801c809b01d4727804d1c1a08bc70180471cda001471f9051174220a203ac01d009b388c0268e4f1cba01be0238e6d0be2001471f85c5160a1a5c4138b0313623582026ce2300de01346c5406f800a38fc0238e6d0f723972026ce23008e39b42f880051c7e17148f48e7310721a34000918a808f01bc672804d008e3832037c04d1c1a012c0028e3f004201d4851806e80eb00143ec8e3e80df0134706804b000a38fc0109113009a383402580051c7e008403a85a70b9608540378e7080eb00141fe8e3e80df0a240268e0d11f24204711404d800a38fc11b8ce50fb2001471f82311c0601345d0874a809b01346dd80051c7e08dc67280211c4608c470184fb1586362c6e9854d157e3582026c0051c7e08dc67282351c6208c47018e5d009a10fc464404d9cba339408b8e22803715340d74005800a339400d8e6d009a08dc706404d803639b40028ce5008f08f4107401b814e001404b8ce4800b078c736804d1ba60014727806b1fe1001600281e31cda011c701823b1c6200fc0268dd30462383402590d51cca04ec5d1843700de362c2a68f631ac2026400d90010e662124901874b0e92135c3aa867d21ae0c8c18e81331cba044c05b80b9073e093c1b6406f808e380c0f18e6d000a08c470690d51cca10dc7118fbd02162b2a026c00503c639b486a80471c0608ec0378167035d011e0f18e6d009a393c8e48046809b00140f18e6d21aa399421b804d081a007c0868a35052e01d2086c3fb1c1a00140f18e6d21aa399421b804d003e01bc01f813500d2005c58880990e961d243a687551fda1d6c3f88e5d04da362c08681f501ce125c2d38e23057607e2136c54d1c46358465b91ca83c7029c72e84250622388a053c005007e)) (q (ReplayFast.packedGroup 6 0x9e6170822704f12ace112883a952b14d486549d1870204e4833480782163692192c5b51f4d0b2e3468e5880bb04141d3880707d60f4c02e828f81fa025c65c420183fe197c7a9405d80ba041440383a707d60f4c54a868301fa098c559826d079e0f6c70b8e291b0237341008e09202a409472c800505260ca44e84201851e0c94165821080bb041440383a707d60dec1e980fd1566080402e817910b92ace0828807074e0fac1e98a9b81fa32e254ac0fd109e03fc70b8d811cb20a4c4f54201840240ba379c4a50de529863079234942b155c2ac893e93cb1a2478e495d8492285412048c7849209042ed8d629093125453b480786c204123dec0df13d91d8e3c08f5b0eee3d7c40787bc8e5b3ae43498f230d1a3ca2349c6890d263c92384c57b18262aba37dd2590ca51a9606f89708a8f0e741cd89248a3711342208d0e83db07b4737450987461422082c105148d1426433937f10d9135e2b588c6868710146ab430d892a29120c7c18f12b90aa629b8b50841705748dc4105820a234a0c6c3ad16b5041608285890df60c349a4865f1f1206343938e251752082c3528e5f0ce619d40878bc5055236320c6c6fb061a0634082858901fa4d24393925e831b16240828f890cbe15a49a4849f037a161c397855108e62e5c1dc8587093e151c0c6815103ce005c03384d70a12142c28d86e110910c3637d81051952127c256810505ca098c2c4872d0686454c2018e4103fa146c8da830d1c091bee54885590df604143b1872f0ec61a0c548839504c60f04384865d13ca1f343e787d31eae1ddc3e5856f0ab24d140568b79154605fc370850b25461222384c3c1072a27941e085590f9e1ddc7a487d30f961f3c7af8709100e2a8a4f2c3e3057a27aa403c4b315c229e2384c7cf1ebe1f347ab8a7113ca3ec497985790e2e2de42e487088ec72a441ca855914ee125416493528c2f12541648806865f125419744178ade4ce2181c9270a2624ca082c8d3148e3d3449785590df63d340828303125e284430b849514ee105c3b14617872a1254537861714ee47d4359877713d61f3c389c2bd18690c0e7a68303125e156437dc6fb12e10c0e5488587037a04142c48a110e26127c28d83030e261d8e5308a788e271564537876323e9185e53783f5a4a629e2181c6fd076a15ac2a8817f17aa426430783f50e56197435983030e250fd630b83f495233d344974a61a2a62c748dc410591a6291c7a68a61020929f62c48ca6820b04144b84a61925e285e2ac86fa93fb1564420c555125520a64148980907f155c2ac8924900b15642aa892083db10ac728418f81be2762082c26d03da127c4028587037a014c2c4883f0a3a05fc2d6909909ae063c30792090e4e48d4082483f837a19742b583b50e2614740bf86b3060504169b690eb0209151e20480d3090d07b60f6826d8922297a0f6d2b903da20147c89157256e1acc0bf865d0b0e4abc00683190cfe14242a3933683db162436c81ed12d21c9c73c41ed9e9a05fc49a88050b0e197c13683d92042210441f8587094e07b2136cf4d04da142c4fe426d8db21624136931312d21c9c79d426d9e9a201450b826d13f929762bc931a942f05fc32f858707b240842d6901303db285c06981ec942f319414148058b12213c40245ad82fe161c2d69098942b176c3184343909e16241a1484f909e125452e49298c561a8a136c93504da282c4948a63141f494c53449298722242415e83bd07c61f3c7af89330a262b7c4944a0391ae27368fa888284db124428989cd04d927f6297881110321ddc7af87d513fa280c50d91f5127d280e5c48adf139527f65408b8913e11a1679386851e5927be4f789fd08562fba4fece47088a335a4f7ce331c7210e466a426da626144c1368a1293d306fc6b349e3894a194a42ec85d018e005a4e7c35f1661273615e89f093630b2415e89f692d3280c52c86c3149523e61e0880f186e2062464c5372355198e46b88e10d8622ca329c6630ca616f242ec85d002d22562ab855511b11bbe37785bc85fb015c17e447587820f2c4e641ed87b207b2181c6fd0b0e127c85d84d70d8e154430786f3203a063c23a8302909315e442487150aae21b43e5852f09222982082cd371b5204146b7485da0ce457a424c49f0b0e135c284850b0dc23342420cfdd23d23eaa41fc5090a02142c37084c48b830e442e048278306209a41cc65d1f2907ae16f8b32830f161c1ec81eb03d2061c5ec482d8a4631e2415c183247120a64ba86c312ad209e0bc80168e7b1cf42d747478af61d1c55748239892168a40bc2e11c551ce610d8359259d1496201852508c914ee1ec853a89f32fa45c88287265613e2359cf91161e179412b81bd07b22ccc54d86b3165207ce5a585bc83e307c40f987388ee305cc004c771001120561e08b06900f0e542ac9352900b1cac72f47f1a1560ab23f7c9c1058e2a123f4c36121511f9e07e8d888fcb0e5c1b592d08fc70dac64c404d82ea052402647e1873607222ddc5b50b751f6602e81908f7300d40d847a386de2fe23cac79514291c26355866f0cda1c2487847a19f02217440b479d8cd608523cccf9d15bd1e563618a7a8f1f1e843f747398e721fba3abc52908b51d5686f92b280871014021474d82aa06aa37fc6ff1ffd1cd60ff8f528e1320c43e3455b8ab6) (ReplayFast.packedGroup 6 0x203c40888190cda1bac32487c10eee1cdc09781c68ed71244953415982b228423a2c0cf2531174e067865f23462cd2104c7771ebe2ef20acc2090e8a04340ac85d30d4f27cc337c56d13ad0566412817f0cde021c0ac850b12121a9c0d345d3a5620d4c0be85d317311a9e1a38ca484b71a9c12d86010d011b7615b88fe8b5f37ec09445358aee29ca104c7450b5e082429a83db14f9082610485358ed614d494283db0b121cac3fc86dc8ed74a1432d91cf125e1b764dc8579077a0adc22c89d10a1619bc53946ad856e11622d7c5af0e8a0f6c2c482090e5203fc73a866b14ed082606783ad0cbe082212cc25922bd14d629a892e8b5f1d142d785359eee499406480bf0a6916be2d789b88cdf20940ac8bc08b5f352c4c687cd1eae093c15b83bd158219b4337892f0f9a3d5c5bc85790f9e1ddc0da855915fa4d143e08023025e1ab453c8aa70dba2adc2e481470ed616ba5e0c82502fe021c0d44bbd985e1f223a2c9eb14221d144694b3da6c2116480c839310e11d163a28ac3167a4a146548bbc977f12544964bbd857a0ef44e8c577125e27445374745967a4a1415e83b1077a4cf438987d30f961d1426b86d116ce29cc89e86590aee14bc80d85110ab2249a5ddc9bd0a2626ca5dcc03121091d164fe892f0e8a26e25bac3b10da2478c3fc4899856e226259ec8d3057a0f6c11e4b1789ca39424e8c50d08b120264e492b3127d1ffe3758aad0ffe202240dc559072a2a0a2c0cd4b126a406222cc55916e90f0e2bc83bb072e155c58b91f108b245fc2e487cd0c663d5c5bc86ab0dd2206a199c58102e21bac199433185a20f0c89683308f6305dc92742138806084c80f464b877e3fe43e687cf1eb6077c32581dc8ebb0efc2af9362842711c424391af0425022e28d808a8e6b0dc43ae465d86e204e228dc65d0a362d2a32ec43b088e1124689437b9a5a4c9421a8d1a81173444695407f811601fc00b4307967a0dec1da83ea850b06ac0d380930a590a0e0d7830703510826141828504120dec12c8c2d03d2079429f80ed0296274230cc65d0e6a02441af86190f61209695789050be114d661685370a6a07a40f3837901da20942f8471d8e3a2f5a3b8c091034d15ae2b58770965b2cb420f4bb381d64af24a2c3711289053616f814d24792eb676e8ee7086634324f4c9e91bf51dc632d877084e7121c56782728d4b0f347ad8f572386474c06c81672536371c35247719bf61dc25d3c0930a5206c2572c0911ee91e9e13387c08ee3121c244840908e6005a330c13f0ee1105e330841684ef093c4c687a704ed1a961ea8ae48ae70edc2b992630d492e9615982590295186630c825b0d9241e25d1c09318212e862d692ae973f1bd451b8004973303a4048814b034d0da6048835906d12e5e1e08f6a972b19ac15f8ece97270d7c2ca4b8f87fa3b4a0a5c14b02b2005a5c5c16720652e261ac9200970f1dfc5aa4b7b8a3a45525b8c209002d2db63358c44961f437c60d4ac98b0206dc5878ac896c3158426647198e322d5230fc3ad0c3d17861d185e096bb0f043ba8777097e3152598cb3108350f7615b834905a20f725adcc7f24b52d463478e6896973bcc78c84431a592cce20f831926392cc627b8b2c83d7095c1ea81ea965b182c7ee82ae81330e7404c43ff825a0ffa3e4c55725e51cde1e58c270f921b8c37387368e331e144368718912719a494646f38de6224a4a7c94f058a250247fc2bf11fd2cae12e8af48fdb0e041b983128e6f1cdc3f64b2784ea44b2591caad11712c763758cd0962b41c45114b13955a25621b3c3c10c3a0e5c61d832b06ce44a230ec7cd0c3a31aa588cc710a5d2c3e24d8532960f08141254095812a04a2582c67522c12c0e1e09366848f086c1234af587aa4172114c229055d2bb607580ef002d2b9610d8e810fad09e602b827895b330e447a4ad7872e0e5447748f391e630e44884acb82ce4da24c2c3cb261124a63bd858e90b3385c72c82911c11213e83e8d628bfb4aec5e742138ad217f202ac05504251bce4c281030de51a4e34a86928cb3213c42c43098cb224a217ec30905f91d361ae874c8e730f5439c47418a1a1d02304c1790c1115b626a856c8a8f0e442a34839876a20e2561c05d14e5211612b87d68b9f0f54422402b8b9e00aa4fdc3a313f51d7e1df875e957f15e45ca42138bf6084a55bc3a327011da60148768808b0eb40224ab5872a3272522c557072e2d024eec559072a2d024d3c9b9131b0ef415b8c6a930b26344ee82c71309263616082b9134d231e3358a4491370ae44d4483b85860af44c746f38592226c161898c8d4b083401e8039156d09e612b827880bb017446943458cd62efa082c049164d0176082834524660172203c569080e132a2f2c6f30a09169635289ea868b041402e825707a22b342f2834523aa041402e85e5068a095c2c485a5159a0f44153869f20d2434c410c361049117962c4810500ba169456685e5190a019483482e11f6d17962c4810500ba16948d08acd04ae0e9c153872305c23e447db82810bca0d847d290690db60204033851d118e100c23245a584ae0e9c41d85a50cbe20841404279844a09e41be838c904308bc65c45a58b4a20ec8d08257074e1c8c7d182e11f4a3e447db82810db64b541b0821d018e08bc28e8fd7104e06b2170c65f1041))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24d494e8775148e0f4459e839f049a28aa404c93515560f44538857b0b1e203c408877713724aac40486210742093448d4b3d84362d4a555c93514e215ec2c788190faa2cf45a18aaa9733474c00e91c2970f274449b4ac9959227025bad30d14e6285c4e84b3d9202285c4d448fd95261d0447e4b2b95a6128c4f94b0fa342291a583c9011392267c5c38f729207155c2ac8902959314344de4ac5a342230a555c9a92556248a553c0332342258a538c03312e112ee25d85449123287c2aa8b1511211d7e0b8875e94db14345374a3fa67614348278a2c945f0b64868817b02951dbe031919c83830f3494f417b83822caa078c76f02f605d407889c79bf6047a48ccdfb24d10c5640488e080670f6448c82d902fa32ac1a990d120fe089c9568f6f256214fc079814b034e04e42f5803322020c5249ccaad145d0d0e102834292330f6495686728cef29cc2c4930d13a214341e08559230a1ad44de467394e617f62b68a2a88e700146e684e51c850f0e2f483c315561f3204ec1b70b1e203c7ad83cd201633448e191d30c6617cc37184e30f8e45d404e87b484d709ac894416382761792060d04f123101fe48a85e51331010e055807f024603bc0218016815709740758473018202aa044cdfb002e10240b1808926650df649c8b5512390876124824b043a0df43398249002e2f2c98f821f20a645c425485fc882f16c42d984168b27164c33b49a7a3ca20424b7cfe5223d21462198f0e8da707940f49085187d1b3e61f803b1529196632c8e5e8ce702245834161960a0ebc1c082ab056219cc82d86d302c118f66f284e51e0108a633a82288c1715b448e438187022e648b8425f8762196c89e856f0d9e1b24594825f0d46189c99c45e5873e15640e3435186a24802263cfcb098e0aba2f0c5e50a01131e1558fa51f46182c8b84307901e3d5c5894303947e123c52b425b817e29ca105c62f08d102fe12d89eb17ca082c183835b06f20d7405f871d120a0f242bd83a50a4618f449a812501b2077c973878106062b1453c4125824e049403d8dfa860f082c4f58be504b601748c790b7060e127c2b4851d125e156426385e10f0225ba263c57b11aa2c3c4044307a31e42dc4978a79134e29ba105c25b17ca27ac105830706ba1624856430786ba0c1c53b84d706ba02fc4fe892f068a142c335926d190e31bc433848f02ce1ddc0d581af0276024c0e3839f135903262898a66817f24140aa9265017e03246ee882700f6069a105c15913d62f948c7858914e2131c105872301fa19646d480df11a5131e02e893510a229b41e4857b154e131c0ef878109f61ddc46a92b3138d2a9e2bd8be917d62352538cbe513d6463c26b89fd154d29b65388a6c954f29dc5f488d294e32fa446749a78af613ec4b7caaf11a5214643e8bbf0e8d18f628e8bd68b7b18f42de4763810e0212291c52317a6024c04a801b024d1c261a2896e8ba70e542bd83bd131a18743e78ab71eb61ddc5ea8f46897f0f242bd858f167a12fc40743ff874615ec973929f0b1e3efc1ff44fb87461d8a12dc25b14e512f6248870884b7291c5f284bd13d6162427d872704b6463c2e9461981be235212dc3ad1586197c912825b270d174e1e48a150c32142c428849f0ad2057426686bb14f2174c5534851942a352c1e4857b10a2077c7a3892f134e1f3c5ef877707fe29c2428cd4b0af61e047ad87771ebe1f34407898d13922b844808851137918662c0849f0ad214746a5857b0b1e424440882b711f617844dd4581879215ec2c085d3856e26e227dc5890ade2dd47bb89fd09f6174c30c8ac28ba7142c4fe856f0cb624bc1ca8b5d039202b42448c3f08da2b243e689a689f74c3c95080d911a62ad406784fb0ba52ad62bd858f10321f544c683c9156a23ea524c83f079215ec973858f253e204448f8a490eee26ac1ff45d38ba62b0a5f7c5570ab223ba5f6c5590aaa23a2098c1310f81131e26388d092ef155c2aa897697d714249364b8b90aa217c7ad83e703ba2e2c8584b6d8c8e0e845b64be9892a1d1a2a4c66b0a912f9e048816725892f7e55b8a78897b2f945ef810d148e29dc4f582bf079215ec4978559072a12f41f1848f0f9a1f3c7ad877703be4d1406c80ad09f6297a5f2c15912e125262ab855514e1250e4a182bf056e25224a1c9610576250a5f0c6591d812f7e539805d0de616247444bdd87261f6a565c5690bc1198602786608b1b144c248858c8f932bac049813b159606ba3dfc68f0d2a31121a5c3bf072e15ec0db85570a1a1d048488a45253e203c408817102d63d7c1a58ae10f921efc35e8269195d2f6e2ac83bf0af6203c4088f5b0eee3d1c0ef8f49268a050c09f801c97af02447b84bd587fe077a5e9c52315d50ffe02783ff038d2f362bd8f5b15563d1c0ef90d90bda05a45e64bcf813a1ece31a86710f6620d2330c39f26b202c40e380230cc12f36011801c920f1a2403e48f191e20b144834bc98aae327a450c18f11412f1e2728004978b16e48f542398472490a5e1c6eb13fd2f065da8bae82b30564508418b80ca062a502c8af092228125dec8110e812e661039328925724ac95589b4966b47bc35149f394a2144451e415982b2438c52349d18a1a24ca47fc6eb123520962b68a3a8e6f1bac45c412f8796093c1cf8559036a2a4c8058c2700fa) (ReplayFast.packedGroup 6 0x4684081857b02ba16241af809102c20ab416e81d7077e081c0af823d0aae172c9b1850b035a059c7a38f5b043d08f61df857b047a1f347ad8f4706fa059c2ac8b57035908f69b38a8c82bf0efc408881902be1ddc7af87d502ce31ac9b381ad151a142c2ab92f3185e0c7a103c3bf0af6240c1038f4702ce06b428589c9047a240216ec35f05b2086c15190d1241e005c0758b3e83af20fc2bd89a905ba163c28589f3035a059c52c81d705cd0c0e1e28a2285cf0e842a542dd901e20440af8f5b1ebe0b745508a2116aa293a16eca5302e22892156d1a121c10586098809106be00744d7857b02ba147426b8343035a059c0b083bf1e8e3d6c3e6820726ce2a3410fc61d1279081e48189c915e227120b0d1a1003a26bc26b815f093e14742bd815d107e16444d481610742442c35d870503af0d4442a4161a3720c0a0afc57b101e20447ad8f5f1e8e07741e28a21144a24547c089988263039c00e815d06be0d9c098815f03ae29cc1038161043e155c1c089c8843f0efc2bd858f0a22087c1c082ad03ba1e047ad8f5f0f9a2b845a186bb171a232a156c50b02ce49045a4421f894626ca0b0c207077e04c40eb8a73003a05740af836706be039c2bd880f102220647ad8f5f0faa2d540ef80d90dea41ac0b0837915de1aec57089a1168622ea103c13103ae0074569836701ce15ec19d82070aae2962103cb2b0b1d075e00e813106be14740eb4131803a039c1b38131040e3d6c3e687810eee0efc4dc8cd3062a18744414207a5d60efc1ed835f0af605742c48f4705ce077c0b380d90356069c582851d0102108453987270dea2f1c728413181ce15ec00e833b043e04c441f92eb13e6163a098c0e7043e29cc09885570ab21884827891c82630d9c1e883a501ce26e41af801d02ba04c43ba8855062a4d6c1d086bb0e0e3a0c18987ed0c7e081c16e8b290d4608c4156413186be04c210fca4701ce285400e849f0a3a26e40ae83bb075e215410f43bb81ce0ebc3ba8314867715ec4078f5b067629cc5aa82e714460ebe1af801d0263057409842e786be0b9a19dc80f1eb6007428e835f02ba261c0d5421f8c724d6a098c3d1074a3d5c7ad8c5115ba087c09842e785b20f5410d82a321a20cec907801702ce097417381da870328ec5aa8f5b0f9a2d0c470415f875e0d7c0af805722e50d9e07385890e460074975865882630e0436587ec81cf007426b8aa50ce500ce2888926803b007408680330262039c4bb8367003a05541d7835f0a1225641dd84fb1296195c99d888914e513ee019801d02620d9c07384fb0d7a252a27dc35f09f51af61dd865712ee24a232bc8190faa334c446415f86be0ebc16c82a302f643440af801686cf04c4553425f8362069c285933482630074086813106ce097c4a4436781ce1af41df801d23420d7c1b381550b12195c393929f1cce059c2968097034d1af68d0836714e615ec986858f101e3d6c5aa930d0c4222421b3c3670aaa29ba1b3c35f003a0d9c27dc50b03ad0d9e1a18367161e0e4c2bd858f21220b0c47c88b886cf039c27d83550af60d9c2c7862113920e5c47c899e89f746844d441d7920a05541d78c070ae2075c06280d1104e13ea284c2d917ea173a098c1310a12195e0198a730c4228fa284c1310a1600740aa83af120a0d7c2b881d701a2060c27dc08103590d9e285801d02aa2e4c5dd4131803a04c407391a109f6154c1df83930af6163c5a083671b9e203a27dc57b149a163c4088f5f14b22a8452a4367872615ec2c7909111f20b1451c413181ce46844d4813106ab155c2aa89be82630efc80589c513922f241cb890681cf4a1400ec9b9006625c400e825f0261032650b85590af62f6c2c7401d803a24ba021c559142e0efc5e6401d961e0a24172801d14fe285c2ac83bf0af60b149b38afd0f9a1f3c7ad87771e8e077c9ac804f025a02d4058814701ce1d6c3b3401d961e00741aa83670a1614340648a8500860d0c51c4043920a024c50b8559077e0e4c1448bcd0eea1f349ac935525a202b409d8347035a010c05586bc86cf15641df83930af6163c5a0880f068e23e49098a3886ab285c46f401d851200721a8cf5b23a50d0e1ea8b3c863f0e4c84882c51279007650b83bf0ab215ec162936715fa1f343e78143027e3d6c3bb8f4703be00749ac4131826226e2134c7bf062108f61df83a30af6163c950929f1022013c3bb81c9013618da098ca71026224d411e893f2342248c2bd858f10223d7c1d08707101e3d6c0db83bf21224a845228f4704d203640b387c106a20c7c48d423d82620d0c8d08935073e15ec2c788110eee3d7c3838c2f04790d0e49a8131068615ec2c7839f101e0efc4ee834711f2484c51d4343a3422962098ca71125e0d5409888e12342296454083bf073e142c2868513150e29a40498ad1068e024c48280ab06ce06b40c188271bf60d0a1b3c13b02963d2420c8abf0ee904c649a81312342292c1df861d06ce28b41a9921282630e7c2bd81b70a160b94286850909f62adc8d08657138e0efc30e8f4718d60f840ef804f068e04c40488b8a938f4c4c9868ac72386024c48286e101b220b44e34657930e142c1aa865706be202604b81ae8d7b08144134131873e3dcc89486bd04d204c21aac809137224bc5388a1700662aac9868a7306aa28fa555ca71142e)) (q (ReplayFast.packedGroup 6 0x48e2bb8122817302244d780b90ab201fc172801d02b223b205cc0890da201fc172815d003a096c0ac80b90a161444267840312d502e608682e500fe007412d857702b227ac2c788190faa02e44c68962821b0b9403f813081730b9400e815900fe02244f58c090e1101fe03f810d142a02e2086c9af011102e6172801d04b6055405c807f13d6022426a810d14f208f42e9892e821b0b9400e825b02aa144403f89eb079202240ae84ad0aee04340b04155811226bc0aa85590aae01fc4984155811226bc172801d04b615dc2c788190faa20443bb89eb07924a7c0b592e701c6038405c807f011212b40aa82e511f626ac0e388c1039105564c68a48817301fc00e89eb079202240ae8ad306ba285405c809104bd02e603f808905ca2b4c00e825b01722854288850b074a27ac1e4815d095a15dc0aa922b0d7605840af893f11064d6c3bf8c0082c3272448083a302c23dca0aacad3142a14442858155125e057e1e484ad0aee057c1cf88e111960584383863f050d05562888b07021b26cc35d8b8c81730224569807f142a0d74044801d13d60f240ae929f02ce1dc4172801d04b615dc2c788111ebe27ac1e4930f074a0224569807f095a02e491586bb021a4d6c46a410d913e0ffc43840b987924a7c0b8930f11760ffc0e1407f85ca00744f5808904b62a9405c810d00fe14440aa81d7131a1f347ad8b5516ce289a0ebc4d5040d0556172801d04b60224552904f133d043604489af0172473c31f86d1076200744f583c9036e05742ac89231202093c4c682b7072609dc3e687c103de0c5a03fc2e5011226bc05c8aa5003a27ac1e484ad04b615dc973858f253e03844078811103205c47ad87770faa04344c6891500fe4d6405a81d6821b02244d78aa5043a23d205cc0890b1230241ae8abb06f22752044c2e5003a056404480b9231e23b205cc0b902aa0b9400e821f0112096c0868933127e24041a589228173055410f82e5003a096c2bb84d513d60a6c14293190a1a4c3405c8a8085370d545268bdd11290a16172801d13d6096c0aa85770b1e4c3c40c88c30faa263444e415581120b9400e825b09aa0d7414d82850a162e1c288850d02aa2bac531428585360b9410f82e7003a27ac1e4808904b613542c4929f02ce05c4142815523ba246a14dc2e5043e0b9c044801d04b60b7414d42e78aa624d216ec4d5231e2e1a14dc2e506ba00744f583c90112096c26a8589261e4a7c441816702aa1d3412f80970a59087e172801d02b2087c044928511d9087e044928510820b9400e825b09aa02249428b87043e27ac2bb858f10321f5414d898d123d0a6e044928511f5087e00e8089250a27f4172825b13d60f2410f83cf05b213545c3835d0aee060e0c1858e843f13545c389fd253e05c448d41c387924a7c987817110ed0226172801d04b613540ac89eb01124cec54988190faa252c4c68963074a45dc172801d04b613540ac82dd011302242ac82e5003a096c2bb84d513d60f2410f81c30536142c288850d1502298c2e9930d06ba1f2214dc1c305ca0a6a0e1c21f05ca00744f581c304b6135456482e70b02291a173c1c305ca007412d84d5159223f4408877713d60f242ac929f02ce087c0448589050a04ec85889ba843f0b9400e825b14da0b9410f829b8ab2007412d8a9310221ddc9aa813b0b12135404489eb07924a7c0b3828510321f544c68a46850b0d74142421f85ca00744f585590386096c26a8ac9043e1c7455a89a8843f0b9400e825b09aa2b2410e89eb0792070c47e880f043e135456485771346116415f89b6843f0d4c16c83cf17c50876172801d04b627ac1e48559253e05c44cd415f8eaa3002044c2e5003a096c2bb84d502b2057c99d80891295057e2ac81c305ca007412d84d513d6057c14d8677097e230a0afc2e5003a27ac12d8559043e057c1a982d90439087e172801d04b613540ac821f05bb4cec1838a92853715640e18b75261d087e172801d13d6096c2ac84d50b12087c8c283c9253e05c445a421f8ab229b4987421d879e0e7c26a8589043a461415c829a843b2a4c0c1cbe3101d057e26a8ac9261e2272098c01d02b2252a00ec01d14e1048e04480e78a1614444c0845b12d50226955888c803b04c416e80e7043e057c1c98123077e007409889af011224fc2ab8937123605c45aa929f0f02142c2888f5f0a96249a044c51d120a0b9c0c180ab0111057e091801d135e2402091c3030246087c098815f003a15641df84ad05ca0874189861d1eb60ffc7a3850b17cd0c4e048855902ba0c4c28582e702ce3d1c3c08777268a02b49028a870a2229a2189c5590af6163c950881101b21ddc9499344860704c416e8123133e413c4e04123843e04c400e89050a3a156404882e702ce060c7a387810eee4d14056812301d60222173c09125890ab6173858e82c3215442f8f5b07ce058210fc01d135e4684491801d026246844d4815f0af61564156821d14b20c0c10f858e86070e7c173c8110eee07240569298843b0b74048835f0dfa0ec43fc91cf15761a7435086550dea0de45d9821c855b156400e813123420d7c04882dd0af6057428e849f09ae06b40b38a59060607745658780847b142c4f9845b1245087e285845b13e5081e5b389f283af077c0ee804f146505860ee8f5b17a9057e00e8131135e) (ReplayFast.packedGroup 6 0xc4c0ef4173836e0cac3e082d302e50c5e4dc82dd125e0c0c18b8a7f072a156461c87cf0eee0c7e62181c8862f0e541df91f5028a1dd43bb8afd1eb61f3c1628f4725a217040b3834715f20c569008a388627013c24b87f5000f1d6c3b680068607007450842dd810e25c214dc943129d0a1e2bd85590b1e20643ea8c39143109b600e89568447021c47640f3877e15ec1c890910b1e4a7c5a0881902ce0d243ea80f282c315646219344821b23948fa895e81e704345c48ad91471039e62f8fd0810f021c11180e714e64abc079851d093e161c0bf85010ad216b403380fb08062eda079c51d093e161c0bf850107b240842d6806701e60a1a091c1e905a20d2450340e7810e039c0e98371070e4a54056836f02ae2b4c930816109aa088c0a9804d0946031406885ef185a056428581e509ee036402d81a702460d644d48207133d048e0d3812305ba09b414d42dd86b2069a14dc66f0572118a091c5890e4e13541ac86f508ea2c8c0918867116a1bac1688d49195a3c5c89684331145048e2bb8b2310da1f2c2c585310aae048a073c1610446021c16e83030626039c24883151376196c14d89b2862b1d5c4d640e78626156418181610aee021c00e8591101e20447ab87771ebe0c54073839b19461f8409d80ad155a0c5c89487050c7e267c35d835709162b3c4fd4317a16e2722073c16106060c4c18a90b707a615642bb859110223d7c111801d132e44a42fe863f02fa039a18ac3130ab215dc16e859110321f544078f57060600744ca839b155a26a44cf8a5d0e262c940be86e1131e0d1c948431392020c0e16e81610aee021c18190b7125e4a9c2488a79060f1d5c52f430385ba05842bb8223010e0c0c248892f255620542858a3d0536116c32d8a5886070b742bb92a70606155c19389228607058416e8577254e248c2bb92a70446021c1e08cd3127e1f4c32d87cb053600cc29742fb92460b9e103891a824722ec09188aa85bb088c469429b8a5213e20b0c223010e16240b0926115a6074c94a8157009a1c8c1b8836f0de60e1c2f7852917c1058614d83d30b1205842fe429b853615b42bb84d50446021c2c482dd02fa4ac439586591baa14a473384df09c23944002860f223d0b7645a8a290616266a14dc29b0ada088c0438589122e05f47b7814d0a7e1cac32c8529236a056c2f5893d124603fc5ca8908859f0b1c2a4429b87a615b42c4816112350a3628888ca850f3f5c8da42859bd23c8426f8f0a84ef3b841378ea484cb0ef4356425f8a22299a111c08706d2088c539808706d203c40ac845113d628ac556886704be26144dc425f836a24ba111c58702fe147424f85012132088c530915284ab05d448c4223893e2e820eac3910385021e5378223010e00742c4857102a6013412a825f09aa161c56692af02fe4ab495c92df06de0ee40ea80d100ca016c033872704ca142c2f085050b62180c1068e6f19ce118472842658b121c9c00e86d90aaa291c2bc801d212613145a08e7919ce202c707425f84aa021c026815914e6143433c8a7884ab021c111825514e62b3452380870446095453992ad07724ae49578acd02a63ebc0628c2d25020524068804d02b215e42aa839104ca142c12f8b4120320d24161899e84cb019c1db801d25f214141a386e116f221bc3ea83df0de6455c89e425f8446234a12ad2810276013412a88d3148e42dc424849d0a1a15e42aa858b10221fec25c86bb170a18fc4f5832f14ed0956286804d02b215e42aa83c10722234c41d9018809b054c02681750e1a30b2026c3d90bd607a40a4804d0a7e197211ec6c31cf1088e2288086813f00744ca408784aa2b34111809f010e08f45204255813e021c29a8a6b14da24aa11ec8151379021e04f808711ad088e499809f810e24bc04f822323ea1ddc408874114e62b345234223844600745668a00844700744578a0d0af2007428692ab1321027e49781b50aaa021c1ca822302b247d40a287750ef21ddc7ab87b70f9e20442e0874114e605fc2bc83c10bda2de4551859115fa2b041a386e10be6142c3479099093614cc31a823d07ae0cfc16787c1013e0a343388835106e09543f982650dda1aac17d423d872a22d440a87131305088e4978087047a05f411191f50eea3d5c5bc86e10439088e00e8223102a264211ec555047a05142f68349145508f61e08555003a088c35a899484470074459421f87820e540da880f102220647ab87770faa2de40e48c9918d60c843d3421d86b24a42043c08714dd081e5568f4f0b81021e0788159125e47d43bb88110e82021c5668a72810f05648fa877710221f3c3ba8f57073615541038a47255a0ee40bf92af07c20d1c2bc925b15461b842858701035e021c2f8420782b247d43bb88110e821f3c2aa85350b1e142c523820702fa2b92103c5c113a626344ce41ef803a244a0ebc2b703870d245cb416186ae27520afcaad145105560a288670eee1fec95f81d1096e11b405683f7090904c607889ea825f0eac8bb41258a1a088a091c98520c1043636e88f081e3024407840e783d21b3c36940b9815604940778dfb24ba005a044c91b02e21ffa03fd04f1449007604489af017201fc04482e5003a096c2bb815913d62fbc086898111da0e84091812f12c60ef415b80e7203104be172815d06ba2e9c4b58511025d))) (q (q (ReplayFast.packedGroup 6 0x4f636f86670e090486043807b12e224d409f407b800e42dc0038fbb00f60484081813d125d048603d8103003a048203dc0071f76021c00383ab00f6050c5f68357030a418c5d1814792fa25445b9896a82870074043800712ae0e641d588ed12fa25642bc81b505a2319c0a0d27512a103ae5898978811349d44f5407b80f6001c043801d011224d4075857b027e0e64096892f0b1e494c407881114f63d6c3bb8f5f06d62d543838a2d185e0d5c708413f8af6007450d891307420ab2096c57b126a24fc54092a923e903ae4ab897512f223b40758980824b239c10c896c81d705140924089800e42dc00383ab003a03ac0968103027a45dc044413d8af627f42c788110eee47d40118a7e811324cc0448936825b040c090ca190046244a075c9fd000e0eac043801d12ae25d44bc897d11da15bc24e81551fd62ab44a8926712b103361e692e709c22bca05bc57b016e1d1c32140c98a1a29fa003c007148d02161ac824680eb155c1344007800e26e2021ca1115be29ba003c2dd010a001c4698b430f9a3d6c7a382c31792010c26a807480871454539400785ba001c0648b430f9a010c06681570a3a46e455f8fdd16861f347ad8f57072615ec3ed8add13d5033616e80c916861f347ad8f4702ce001c0218f570af61f4c3e58b790dc2033428592a305ba15ec1df8b430f9a3d6c0ef80d91e8e059c3e987cb07261f6c0038571003a29bc53c89eb0aaa16341db91bd1506297c53b882d07da196c3068faf002e4cdc29f814902720b8c2d440cd898629ba021cb430f9a3d6c3e987cb1eae29cc0668043194214bc2488a770946297a066cb430fa61f2c3a087cd1eb62d542bd83bf03be03647ab83930fb62b044f88a2d0cd24a6a064c08511a501d616183bf00ea19241c98b430f9a2af42bd80b71eae1f6c5bc8ac107861aac42340b597021d0204fc36f246d0216003807b8f0e0dcc5fb814902a6033454b8571010e02145768095025201ec9268100810b457c0428120800f291c00380b505ba285c04f889c800f0b7404f80b50ab215ec00380d9077e077c7ad87cd25a61e043bb8f49268a0e541f192a10a164c5c0da801d04ce0d1c09d90bf0b2a281204fc0b5000e0b742bd80d9077e077c3c087771e9204ec2ac92a10a163d6c3e692d3068e3de406480eb025a027c3f291f50b8227244de899f01c615aa096c0c9077e0e542bd80d903be3d6c3e683e30f061ea42ac9317138a263c347829e81d726344f540c98af603641df81df0f021ddc7a4813b0ab24a842858f5b0f9a4b4c1a38f7901d603242ac8777268a02b47a4813b003a26448fa85c1136a45b4204801701c6267a064c3bf072a15ec06c81df1eb61f341f192d30f021ddc7a48559268a02b43c281b50192099c096813d05d20db209ec01d1436196c139412d987229da079c0b901c705dc0a640c98ab2082205ac007044615ec06c83bf03be3d6c3e680b511f6263448440b581b224042bd83bf03be1e144368f5b0f9a00741c989130b82246c93586690981002643387811022010c2c74007948e021c003892f0012251c50b889c801324bc0038009142e234a004c92f102a021c4468007948e001c16e892f0ab227ac55a801d142200244dc4007800e0b7449785590af605843bb88110b1e0e543ba8f5b1e8e3d5c1df82890d06040c05a857b1eb6077c00e8a1102e626e205ac4e116f1001e0038a46804715ec2ac858f068a203c7ad91d310221ddc2ac85e526b202d40968f5b1731001e53b89b9000e008c16e892f0ab230e43e78777268a02b41df82c515fa3074247813b0a16481452f404f84be2a12013c093080646e423284191fad008e00380c90046009c2ac892c804f001c02780c90046009c1c88af92121008e25680e300450326043804f05360324043826d07222a8c40c80f30faa30d44a040f3810e20643ea898d12a1013e00382dd009e038e2ac892e809f0efc2bd84ad0b1e4a7c40c81670faa008c01383910b822d041a38314804f007448882871325008e2bd858f10321f544088777077e4a7c9508c3900460e4407990911e924d140a0809b25e2009c3a94023809e00744798f49268a008c096814701362192064c5590445001e0038a4681633d6c7ab80438b86474a003c2dd062e24bc058809f02061a0c4de8395077e15ec8fa81450eea1ddc5ae8afd1eb6010c4088f4703be1d04166804f000e1eaa058c92f0192050c09f821f13e200260e383950ab20efc2bd898d056e2d743e68afd03923d6c7ab8141027a02c47a381df0e2a138407180092221071e0db83dd038d087e1ca855902060b4c1ca83bf0af63d6c7ab8f470e2a13841df857b1eb6077c7a382890d0605ca0e3c5c100861f320a1c3950ab20efc2bd81b708b227742c7880f10221ddc0e381c905d21e9a09fc3950d060efc2bd810323ea05143ba877715fa3d6c40882b71e8e077c3a08172819324bc00e8a130d060efc2bd81030192144c10f898d056e1f3460e8afd092e3d6c09f81430fee3d1c0ef804f01c21cc210fc0c90a1a144c1ca85590d0615ec081821f0b220994169c775063d09967ad804305a5087e2ac83bf0af6203c408821f1eb61ddc7a3866103bd03262bd826501910b561a4875e82e73d5c02781b70e2e1c542f983130f8205cc19582d50ee50c4e12882530c210b4e1df857b1e8e) (ReplayFast.packedGroup 6 0x413c2bd88b92306071c44192e7253e334480588b302ce1b84149834f08b2230a001c00312e100de1c887128007000c00e89eb00f600dc03a807719522d1454680c9127901de5578f5b101e1d0453f407591be00de00189eb1fde27ac1e482e500f600742bd8075095a057457f866b10da31bc3c2816702de05ac8e1815101b232a45a2803726c2321c1a2848f0a16220c03b835d035a020c20888cc80ef007413181e7118501d600e826305ca02dc03d89eb0af6413c57f866b10ce21b463787850f96059c0b791c30e82038445b8077112a23641a280750c6e142c45f874d10fd01de00e85891f223a1c3648bd1060a0d3a017c3cd0af606dc2aa850d093a3344973900b22ea1b9c06d87b2800727ac0018fef14ed000e45488af00062344561866b01fe225c15d8e1e800707bc46a88d10aae02d41ce83c90af606dc57f866b16da321c1a2886710d221b47ab8c6f188a123c27084df09b63d7c0b7816b019a191432086910f8a1c14070846f0f6a1afc31b87510eb21cec3ee87c700060fe42ff82950e7e01dc17682eb005d07be468857b15fe21b43e5874103de4d840038fdb119d07be2bd8aff10da19ac63788670eee06dc1a284db0f8a11b4003856f0cca122405680d50fc221f20f5c391150505ee00e8ac3117205c494f89cf051902fe1d6835302f602fc16c917321a22dc20f3c2bf0af6220c32588e0828b1ef40a241e591de223c40d897e83c315543a0849d0a1a18ea0edcfdb000d072e7a68006838f235c0c28a028383248c525800723ea2b0c0c2c7771779060e3cd830682ef15dc2ab858f0eae0a320b9c951142e24220b6cf9f123503262ab8b47261e097c3ab80c882d327b406f897282c7169446941618c0e0d020aac8ff126d053639b8004828f15b445c41458c3222aa0a1cda71b3e13746ce414196aa28aa09fc41d1996019c0f2413d985a079a096c665234d04967af8777074644a40e5863f015a464a08fc39b10222dac40c411b93d61a6c53b411992c61f8c4c040e78e8a001a022c35300890376548800680eb0e5c2ab857b062201d43268b76817f0d4c51740bd89aa2c5205dc50b0a3502de26a80be814f06fc0f5407b85ca096a01bc0c704b1000e05e80030175008e53e8006804314a42018ca30fc204ec05680a7171a177407340079372008c010807b000e00dc85b852908b629e2053c529171a46d425086d6806f29dc01182dd0af60c2c01b88d2804f024c2948403004e1194440846a811314a41098361010f0494993407b94be0b7401180370af61dac469403785ba15ec00380230ab20d840489299006e4b5a011c0070046008201bc0ad01b24d643ba87771eb620440ed858f02ce3032011cad3125d00864dc8a6f003a155401086d9006e284453c86c315be215442f8f5b0f960b742bd85912386043c7104021800e42dc53b8037016e1254163807b1f5e02b42aa808700460ddc40987610232037406d811b10221fec4079281029204ec010850d14e64dc4370808880433d6c212855526e2474c37080a7093a05ac25b80210e6502de01b8495010e001c011807b0aaa15e405b858b0a164cec1b080970c1206ba05bc3ab101e3d5c57f8140814f29cc044c82d01a101ee53b803705ba15ec185892e8047297c01b80070046155400e8513092201ec04484bd0aaa15ec2c5880f016e0e6405389f907a249cc1268a3a816f02dc50d4089803a01ec01b84910a26021c4c089570ef6029a03dc037000e008c03d85550a2612f41d4808880f7001c85b80070046144c1d48555000e021c93a8146806f00dc46940238046144c52f4023803a008c08f807b004615542488b11044615ec0f780a7025901ee01b8087003a220c1cf888d027e22ca011c037000e008c85b801d010e04f42aa807b0732249c588813f0ff904f62aa887b111622b41cf813c8047001c85b8022827f155409ec1450279008e01184910aaa2c444974023806e021c00e85550af222342c788110eee2734458802310e901ee4868a09115a254c2bd830a806f001c7dd803714dd006e00d81b0806f00dc003807b0a160074289811f01264c9c0948361024b024c00d8aea823f05345054037800e42dc0038fbb14de049409f830300f6001c00e8513028605341fa857b127e24f455088551eb60d840498ba317a6059c0bc818502ca246c01b83c503c2047a0a6ca0f124d050e03d8513024a04fc181800714be050c1b08ba323ea1dd47ad898682870c0c09f812500f6144c52f893d000e0eac2bd81b706c20e648318ba31212061463382d1123504960438975028604fc181807b000e021c289812506c2148a0a1c08712ea001c1d58223036a04fc181807b010e144c4be896b06c215e41cc9063174625440c28c6705a2256209fc13f00f6001c0438b87028629ec2888a630a1628fc05883570eea058c57541438a1a29ca09fc07b010e4cea090c8eb0a1a23a203dc0071f76001c03d893506c2050c09083cf22ee0dc409f413d8af6269c2c74121828615ec048800706c201ec49a8121025a04f42c781c11022059c3bb8b2f034d04f603d8143024204b449a92d701b20e6436f870510b61edc42a8f5b036e246c09e83c505a21ba43728b4d0f8205b40b4832904a2094c0f882f6828701ec043801d12ae021c476898112ea2b7c42f83e715ce4a6209fc57b0305)) (q (ReplayFast.packedGroup 6 0x17400483d9004222d2011c1cb004624fa017c007015e000c8d0802f0aae00cc01b83c70dd60c344064037800e007400191a104ae039c02e800907b2008450e4033800e000c0738ac4805f001c00e800304ae039c02e800907b2008405791a1005e1564019802314ae036c5124033800e007400180e72342162474388c4805f001c00e80032342072c2c48e871249008e003801d000646842c48e8680430eb459d817d06a632ac24690888013001c057801d00060eb401080330012008c7cf88671625008e03e8009800e007400181cb006600842ab80af075a413c0b68008804302bc0118021005e0324019c007003a000c8d085891f120112017c559000e02bc073801d000646841e6904f005e288c50b817a805f187c1c580448043001c00e80032342072c2c480e7015e15dc010802f1d0e256c4b283c703c900be003801d000646842c480e70042008c057904f14723a1c03f8617117500860018007003a095c8d083ad0b1200843948ba917562bd2011c007003a039c02e80af000646840e58023005e23bc472802126920f045f68074805f001c00e80030d0602bc07381cb0512413c32f8c2b008a247443b8ca9005e0302011c007003a000c8d081cb0b12008c74388ee8047001c00e80032342072c2c480af209e3a1c3948c4d1239008637e80a7017d001e50880e70066020c01181cb0006001c057805d074e15dc2888a1501ba00dc01092071f3e219c4088aad02ee164424a875700a6013c4b58a270cbe01da010ca6900421dd47ab8aad22ee28ea01bc0af000e0e9c0e5807a806700cc2ac809d0106072c2a38023000e02bc02e803714f2060c40888190eee0dac3ea8021164a27ca01bc0af11c2047c0bb4033804601cc04181cb000602bc0198883142a00dc1738b83127902760118a6d015d020e073809d004602bc0418003000e017437a81510ab219947db8f99015a1f843ba8f57016203aa04ec12f0107039c041809d000e02bc10381cb00060b9c45c8559142e00dc4ac86b31471036e1e386eb092a203204ec083000e02bc02e80bd0b55020e0738023015e001c0418003013a048428685592306285c01b89750d6629fa04ec0070396000c09081c0810702bc00380230396000c09089d080fb072c476402381ce020c01180030b12001c057807d0ab22a4c40887770fc202b404e80af00fa2a4c4078f57155a204406d836b194a288a06dc0af00fa2a4c4078f57155a28ea04ecfb705c248ca03ec0af0aee072c03e80af0396182a03ec5570b1e203c7ab8aad1235008e06d81470ab2000c01183c101c23292011c1470046020c2ac80af152620443bb8ca302761f8405688190faa3d7c001800704ae038c2bc81cb0a8e0f540ac807d1ee618fc35d86c109160274204811917b2487442e41598106296208fc8c30782047c4704147810615e40e5800300e60f0449f8a15148a0386262900b068e1b844494083828e020c0018007015e05642ac8a9310221ddc3f080ad01c10566003805d0dea054605781cb11fe0012041c1470006001c05781510ab2020a0a8c0af03960bea090c3b50241051e0018007188e001c1da8023000604867c88a7d0d9a1b1c59492a4821b072c44140e18cca3eda041ca9310221ddc3f080ad107229f2011c1cb0006008c49a80830af2163c407881110323d5c3bb87d501c20e6c05787e123ea2ab40568939000e01f41b5863f19323edc50f40838396008c49a8003000e036c04181cb038103860e589330046072c33c893e80ef06f41ea8257074e3edc1c680d3018e0b7c5ec8ab3002d008e01180af09aa072c03b4023815e008c00381cb13fa000c041c3c1201619a495240738396248a011c4d50af2072c0018589000e01cc34c88050b1e20443bb80230fc202b441c872a804715e40e5800309aa01cc402858f10221ddc04180070512248401186830d6600bc08640738756001c7c88665256e01cc88087390db5036e0018c47000d03363758958819315b44ac40b784ae0f5437f8fab044e09e43278280816b08947ac40af800e039c5614003800627aa01bc579078207aa001c003000e0e9c01b8103158615b48bb8a2a80f745dc03bc56d0dea001447f8077145900de0018007074e039c5619177028d000e0e580af148e040c0038ac30006056401b87d30f961e6c2bc83cb0f9a3d5c38a87170f9e1ddc15e807b125e156422c8afd0fc2142c26c813b015a4afc902846d0826197c7fe407b820601ec56140af81ce234a041c0e7000e2b0c43c88bf00ef06148fa400381ce000a03ac121163a238a001c97113d6234c0038ac3039601dc03a857b036e000c1e48aaf01be1e043c2886d15e61c5c37386e30cda29e42ab930f09b21f0c23680830cbe2e4401940839ebe1ddc05740098af6002203bc00300ee020c85b88a902e6277a041c00700ee01d42bd8003181e4d244698a470fb6285c1c8891280ef076c03ac9eb00ea01dc0e58935261e020c49a930f155e1e043bb878510da15ec1e487170cda037c57985f31ebe06dc0038ac30dc613643e18a8113a202be3d68f73225202bc2e4878e81071434041407593d601dc0e58007126a01d456140839586001a03bc077000e2b0c4f58aaf1eb6203c03dc74114dd01de03b800726c22b0c03a88a880ef000c32d8b850d76001c56181cf0276078453740758792) (ReplayFast.packedGroup 6 0x93c3358aff18ce2e5c435831d05390276057808b2442483405881e3142248342c292210726495c28580b503ae02744fc40b594762dfc51640b18726244c48d81d71211022e05780b5125e02fc4b8808b142215b42bf83bf145629dc58187cd0f9e3d6c7ab80b10eee2d8c0ee8ac724d647d406c81670dc213943348a6f1f2e149c7e58e44817f02bc05a892f036a0e4c1e080bf12ae25442be82b7049e022c4be8aff18ce1e74433886f01b21e943ea8385188609d205fc0af016a022c2bf8393023502d649783c112e202d453c40bd80ce433205dd253137902de51a8cdb000902d694c92d7015a03643d690df16c502be3a289b8814f494c516409d836a0e441e0834905a21bac0ea8aad05f2219c43489f10e7e1eec145408b8e36423c91d8b190a4e021632d827d152a171461f4043808629e2041c07314e607d4004407f82a606a46f980c5104d01f604580bb00fa2d2c21f8efc80fb112c9a5407b9cb6338c08b8e2080ef1e645634073a31e001c508405d9cae38ec7248cdf1c5a36dc6fe84270f1500de2c28650800f00dc00383a924e900de004800700ba00dc523807d00e601dc02684d501d6256443381d51ebe0b0c56f894b1fb625d203bc8b900f62232039c07700e6260451d807b8b0a0f6409140738a7648a44ac8073129501de470853b111900de003800900ba48843888a4714f201ec446857d00ee2b7c01b897480ef0f041c8885510c23d5c3ea871724b619a4370807712960b0c1ef8347251901ee00480070e2229e4469807b006e15fc03f85e90f9e3d7c021407f937a2b7c352885480f70f5405a8a9e806f149c0ab8567006d01de0dd83b31e96030c05b4037a4ae00dc29f92da80eb1adc33a86f080bb001c03a805d148e013403f839d00ed017603a800900f6020c51d88e100ba2a32041c0070a7601f403fc959111a01744be407d872201de2bf807680f701d40048007051202f452c8a230a764984168857d155a258c525833310d205c424e874309d2139c287854e80ef0b5451540758012001c03b80750e061c9436c823d14dd01de1ea92210ace49840ab852703a64a5439283730b3e14fc26590970bc61b5c7d291d480eb00249108971000e01dc5468faf258601d203bc0770012159c003807b077e0e4400388d305920f8c3e692130162068c70c407b87220f5494083e511c20dcc10d83bf05920ad41f1407794b23ebc7a680758ae6001c26a82a306b2034404090d1260e205c04240738586075202fc0031385017616481d4805f086c90f402187822d6a003c009250e001c508401da10e1c12003c021003a001c910866e804300840178f4d000e0074910805f02ae017415e88988043001c010801d00be04ec2c2849d042e142c92b405f8ace161481187a307c901760ea8a2c803b000c4fa80210e06001c26a801d07b61c9c01982bd00ba1bd40118ed480bb4ac402e81d3252a0dc483b818b06b21f4202ec003057a0f6c381872705ca2e3a010c05f13f2001c03986f92442017c010805d13be0e444d881c313ad01ce00189f500bf001c0049221004200bc15e805f03aa28ea02fc0070b0a0b949408faf258205247a680d1018a15cc09e806500b60904107928080bb1c6c28f402f8012001c91084d50dea1be4017404f85822952010c8a90066008438888e0804300840198007244222e40ea82bf11bd008600380330df2230a003c9710042001c4698e0b13d500860108ad314de001c0108ad311a60b9438186d901fa1b0c2d28d888043258c00e80070e060b9401085270ace055c92b853f212e11740178037a52a074c0ab80e301a206040d4805f0e69008601b88c313be226c4ef80070042230a01bc0071fb6230c17287030db225a44ef80df0fcd00be05e80048043037c1728020803b007400184d524e62e7a011c003146d008638180208013000c53a4007800e27e4017800313ea001e0048981000e008c4708009801200be3888037005e27e201bc007005e0e442be869b151900be4f58007001200dc15e802f250205241db8dd705ca07544ac8f4d0ae60acc0684037911a00be011857f036e0edc6eb80ad077a0e4446f82bf15fe219c43787d510ae00bc7a6889c8047037c61140098006001c4bd83910afe1f6c0194007800e008c85b89f9000e008c85b800912e60ea439083ef079606dc0a28f4d14760b440ec92ed1375008e0038037004627e400380370046260401b800700463d342be88e101be2a3416789c8804715c40118dae806f000c4fa80031e9a25ec001857d0066037c54482cf138500ce00188dc800f001c00e871114b100be3d28b26800f3d3437980fd01fe001c6c9818f1179008e38f8822804325a436c8d94803b000c521400980062a2a003c8c713b1000e0018007003a00243978007003a000c12b80e700ba00241ec8021015e15dc1d6802f0782008c2ab839700662a0c01b8f9f10ce057a01bc0230aae00bc1cb83c1015e15dc0198a83039624f2019c023000e02bc00e83ad000600dc0198aad1f3e219a01bc0e70219008e01783c1015e008c2ac8395006e013c55686eb10ce21bc40687770faa4d1408a83e2809f008c01780370c2e001c00e800304ae039c02e800907b2008451c4037805e008c2ac8007003a000c12b80af00662ab44338777268a02b47c54033800e0074001825701ce)))) (q (q (q (ReplayFast.packedGroup 6 0x179c7ee80d50312061c2278613223e3f24309810105fe30fc244850308e21bba080c06d014212c408041878ac611f40c341899f92184c0dd8189223d06ee02092ef01aa015c7ee861300da005c05081bb228e0e0c88f41bb8ac6061e04a8032829f4bbc036801715da02a401981950aa10356309837f175e040c02092ef0c2601b42f38057030e028400b80d5176a053c875900f0845053e25384a9017a07ca06ac18708fa01b405080d5029e2b3a0dbc72d0d161a4476541958c2601b42c18422830f184c1bf8cb882af0d0458086a6826f28c452f412f825e04dc0ca412da48600245848157025905e695b841e82e729dc33589ea829b0c3c52f413f803604a203ec07d08d6297a09bc697059504be70d8b511ca9047e4d4871f139103d652f81ed1c8103c67e5911f0555034e08681f881a31cdc46d40bf8dd6267a026c585001100660268481003202c683680088033006452f805d8a560022026c04d16ca00dc05f404d8032297c2028a95004714f4004401987b2006401185630b0a322c836402381a200641ec8023251e001200cc00907b203c4058804d01a206ec2c2856320da00dc29381e90b42066c38d801911a62ebc06986d9175e2ed403d811f05e2284200cc2e5084a158c2c285a100a641b41ec81e9032e066c07892ad14e6149c54c803701a206ec0de920f0d72081415386b1049611c435090790d52053400c8baf0076001408f805d025e173431985f30e7a07ea068c42507b20342058c0b1001103469568b308163158c2c280b107b24ba483640b1801216142b185a1001210940dd80f5027e1e4c0b986a100a60f640de85850ac641b40f490d502f202c481190eb026e0342058c173036e109407880b114e61bd487f8baf0e6e2eb2058c3d903d203c40de818709da00ec5d780b0827f03d421283d917e647a409f81830d46161c1b9865b03d20fac41792570e4d06ee1ec906f001105ce0dd8172816310248e88545016222720ddcd091a0e10cc76b41b79d4a33dc2198ea281df11a40778a5e8367119c0ccc9ef14bd065670b868b1c3d021638d8085211d05e6928803680ff01a40db819902f216bc0db8199066a0d1c0e0863f00fe002493d8583036615941b0835f026606ec36c800300f501fe0ca819900fe06da0e0c1b7033208d419a80090b060d8409986a323de32e446941bb9172230c44188e1078e21320dbcfcb046a066423481b7066a1bd42fc8004836f08d40cc80ee805f0f540174007a3ea3e842ad4003942206dc540800303821e52001ca111502000c00389330abe06ec4b483c1040e1ad451689bd244220a470592c313e1001e5088103000d070657480028377284454080030e4219ec41481bb247e1e520ddc103000e24cc2af872103821e043bb8149037507065aa8c4b145906ee3f0929d015a26f42b189e0836f1b0c53c419f8e422c620bfca19151a1b0c53f40238dc2008c0bf8587191614120c7c237055d020e081808282e3025c8a7416f99de13dc65d416d874e095c7cd80cf047209fa044c08907a23f320b5c96f098d04be72c8e4b08663382044c08906e649d2077c16b02de05b40b88d1c81573eb451c4089a34202ac2b081390e420f449378527017202240ac84cd037e014c07784070dae299492c8fa507d204bc15840ef9faa442c26885970a8902ae1e880ab01de434c7eb40ef8156049c0778fd6831739c4076c0ed0d121a1c75f418584964954120413987a20fcc1f88371071202e42d1853f033a068c09c41839fca107a08fcdf7199e10cc6fa40f3807604a204ec5b5272501de0be80770d0602741e8821b22ee0dcc3f84077823e0274004920d0dc203cc1ab83f3215248644be807714fd05f65748008823f477408f8fbb1225047e004920d23ba255c04e86e123ba00241e8926f02fa0cdc0c18ac710ce3d7c57980d905560dcc08f8a191f02286a0c1d1dd0306095c4ca4183813a05f419b83d1055603643708af282fb00241e8926f241a02748ee8f9b215225544ca8a190dc22b1c8528a1a810f14ac043809482f73b143438ec682ef1594004409d86ae02720bac5f72265054e0a986850d0e1a2c79f41739db23b6c2168d0a82e305bc2188d3882df05ac0b68447085e347a0b6c44b089221420b5c37b264a113421b8f0282bf115c8b341598a6e4662037d09d00de102a0abd0b51f21054e7a28f410d223cc20a8d2490cfe44e20a4c5390c45051e2b18389187e150492541458a72296a09ec8c924f504ce2d185a70b3903b676686951e5d03a656a80e90d8a05d43b18ad501da16ba097c11d0035048e2d885b682433f7c2c9411f8e42485a039c07314e5046e349872d0d1e1a5c79e4119886e007c0cf85d1161a2b6c3a587491fda19f40fd8ae30662435a086c45f206d03ae25987688007000c1fe40e780061262070c0031511037e1928fa881bb1b547b640db83fe0eb47c58ba522e503161b791908187197c92840c19d7632e205fc003173d02d6001893a81632a3c13782711ac902be2be83c1036a157c30e8f5b1eae474c8e18ac724d61b9c2718bcf0a6502761ea87b10171022e004801194e602bc0459221241a027405881b50266483491080b50afa48341c9801103ae075416289f68023483491080111472275c162866b049e085406c825522d502d62be83c10726272c50c89ff056e) (ReplayFast.packedGroup 6 0x6c40b38081011a02145e29297246a001405182c724f602aa051c901023e26544a589fb0c4902167b0934d16c100de00483d106c20fac1b98f9b2152020c937835b002e040c36c80370b2a06c4040808d010a028c0ed8e5b014e354c6ac8d4d09662002053d085242a2cb48578fa30425028e36c817f143238bc6dc8d5f05de42147be8e00810b42a404282c7016624f2042cf9b07e60f6c480811f0176265201bc3d106b60fac7cd80070206073401b808d014500de00b800907a23e6c1f5838f06e604ec1ad8103039a020c93786d9006e001c41490a902fe0b1c48080a70026059409a88090109029e0e28c510ee902161e88103020e41040c1921503da00e67d1840a806f001c0818d5f020e04446c48ce3011a41040b2401780ba002400b85270a4200dc85483f30e3e00e404e86f51f8e3ea48bb91dd031a0dc49b9819b20722ac4042881f025e05fa01cc017006e040c2908073000e00140539177079e4d9401c8371067a08dc10d80c0814f005c01b83f30e3e42a429081030a4e02ac16086a71f3649d48d080a7034207345d740a7814e468405bc6a7058202aa053c6d901560b1c0ed8e5b1c5236cc17989948073040c0399177079e0dc41d3833d067e214c0cd8103175e32e487f81b2806f0d8400b402f86c202dc4104017802e00dc00485210a4e00bc053800702062ebc65c80390f3e040c65c8083175e001c05f8257260641a499f820100ca004c32f81f3034e1a7c11d84fe814f005c01b80090a42149c01780a71662030a06dce5503ca38d2053c19923a2091406d81110216083c053847f1669036e66e816919ad005e00485210a4e00bc1ac8017031902a669281ad1a65013e08b8806802f00240178037009e001c00b803982062a6a00bc62b06b21484293807504360a8c0c0824123a200e41068017108a02a40508fc48073040c01c80a2809f189c1ac81030a42020c003804f018201d42e7821b032e440412087ed17821f5a060c103175e43e465c404f8c56189c27e8103110e011406d8221018100de017804f006e0d6410d92c712ba180c300928c806f00242908036831b092405bc24b10a602da0b4c1c319b1029e6bf81d31b09028e9818cb0810b38f472681bb1cd500be004819b005e14840418527011a02040d281a1000e085c0428bb10146040c539865f10ba063436c816924022c140ad86f5000a0dd458a8155014e0c242de40a79652080c05341698cbe030c8b782a9207216c42d986810611028e056810314e6035c05180bf0fae221447b8215079a15fc4d5855d03921dd43bb8f5b0f9e077c5ce8169114217a44c44217805e013c29081a50336480401b415b84ba095c06b402f82b6001c0cd8521259200dc01790ab0439056e003819b034a020429385212592040c07c906904ba056c03ac02f043a01d4558415b817e48a410086d90006412472d4007800e0024910815b02d614840cd86c50185085610a82c3057a262a10ac9a50572276a0adc16b02b600249108585000e148464583d3018505ae5ac800882b7002403d90a902b6488400380c282b714847da40c38dea1a9c00282bd162901ee003807b009f26c402789de80f7001c7cc807b05720b044e2407b93ee0b1c4c7400780120f6495680071f32488406180378dea001458a82c90155001e01b808d07b24ab491085850106030c3f7821706b649bc1b0927506e61bd40b5800502aa14f400385270db201ec0bf8a11058e26f43618824800f1bd400287ef03620854055815b215e0b1c1918689137a20940038994842f0f649569221017d08560e5803f0f71030e00483d9255a00dc91087e9018602fa053c8251786279c05340bf94e61bd40028b15058602fa109c40b0395083e6aa81d31ab508261048cfb039e3ab2104c1c103aa33e2103c5831fe5081614b832d09a507fe005840a83e338e40f88e6083f3459c27b812683e7397c72081d7035a07cc73741f5846608d407741f3a0ea3942008c5210021072e0e58e471cc206dc71c41e183e6075c0f08e5283e738dc0bd8e3483e3035472a41cb83e2072c0f08e3283e339140dd8e3683df01b453941ed9b0635fc0db8d7c83d7141c0044159949e28644b08b1b144104f62c18159090604f20f3c44314bd07962228a5e83c3110452f41db8926297a0ecc43f14bd075e21e8a5e83ab112452f41d38872297a0e7c43714bd072e21a8a5e838f10cc52f41c38862297a0e0c42f14bd06f62168a5e837710ac52f41b78852297a0d6c42714bd06262268a5e830f112c52f417b888e297a057c75d015d03c67f280f0827b148409e41758d3e213a06dc35f01b5047608e8bb880a301440ba410d8bb20432074c0e90011053e005861a8203066c5be40e1a2ce41d403e40d58876297a05bd1d1036501b605b8b6e80af06fc2b185510b0a4102020c05701aa184c1bf8041024e00ca02bc23102020a9c02b86a302360384020c5e7008201b4309806f0845046e08d872d036e05ea037c56300dd015e309911f08f6040415082a501aa015c02092ef1fba113c11685e70c260dfc1c181870a7e053c0c4820d04f61bea0c4c2db05fa49da0c3c47b08ee015c2a884a50ca62b3c17e81ac82030354116805700824bbc7ee86130bce3f240c48187020211dc89184f50376161c59b855113c608320ddc10101fa11fc04a8fdc8203)) (q (ReplayFast.packedGroup 6 0x2641358c90803b0b442af83a3003a0bcc97d41838c0a2cca0b0c20919fa071c757415199f63ad40c4820920ea3ada079d33f006b00d4079403d8482092401e928882630d64008813082831484004413181b60584318410ba1aa069a06fd27b0011036e0088fa881a700d40a8408581be021205fd2ff0022090a054c6f5015102d609481270352103c03380d2816700446b140a981a20012047c563228d01ee008863080f311f44f440558d1202ca015c9e51d69004600885d90c5a00ac7ee823700a302d471a402d828234c2015c5db002237dc01585d90baa175c315862d0b6201547708ef51e563a6c01691c50f1219f403c90fb063236847d1805080f300ac00885d500aa3b842eb8f2b0bb637dc2ec8ef5005a47143c4867d1d3618ac3168f0500b22b8c03c90c101b501563158fa300f6176c0088df7005617642eb862d0b6216fc05490fb063241d48e380bf09aa0154085808f00a2365c6d18b5f1ae9023e7498e9f19e23a746ec81e71d32425475085f30652023a028c0511a623b8c83281e71e5e425478e410b9d2a3bdc0288d9a80ab1e5c7f681fb02161e5c7f681fb02623b947498d0b1dc6365c6ef81e70c660a6402a8edf212a3b9a098c2f11cb502a62ed80111bee00ac2ec85d50bae04c43cb8fed01523aa2098c02b0022176431680799d4a3aa47478ead036e016440190d71d6a01e46ed831b1d7e13cc37b407b8bb600446fb802b0bb217542eb862b0c5a16c42df824121f6060c0818fa302620a2457d807b01f904c613781310f1a20c43c4867d031a2b8c783868921e1063674a8e97036e005c74c41838b7e175c2ea85d9002200ac2ed8df704de04c43c687af0f1219f42d8862d048243ec3158fa310b20b343448f0715c63a72098c0a903ee042e9bb8ed881b70a2483e8f28816704c47544085810a3bea054c02d0e1609dc8e28ebd04de3caa038c3d107d642bc7c9404f8bf61aac102404b84de1faa00fc01f25ea2da2024c6890c660a442fb86708057071411a823f0022176c2ec85d50c5618b46fb80bf0092036c5b487890cfa060c316862b0bb2004411f8235038a176c6fb818d034601242eb80a9017e175406d8b690f1219f402587910fbe06f40158dbe8097343c74a8ee9169e2b8c0e48ef6809306340d185db002237dc0e2823f0bb2175c22a80491a1e3be46de8de1002e0412024c18d081a068c28585db002237dc2ea85d70c5a16c40248f2b016606646e04049802208d40c68455037201240d185db047e176405f8df7038a175c3168b690f221d3c3ef804f00e1012602580491bb1013e2d885bf0216100418c8d71096a013a0dcc18d0346176c008823f1bee07142ea85d71a5e34cc663826f05ea12d40fe418d8bb6004411f85d9017e37dc0e282350baa175c31685b50b7e07340c681b91a5e34ac5b484af1f7106e60e681cb03ce3a6478d8b690f1219f45a78f1d23d2367c10881b9063617ec4318f20839b072c77a8d0f1d2a2da43c487910cfa1d3c5a78ef723d247fc6cd41cb83963bc468781cf1dd1072e0e581e7037a3c020e5cd1b036e34aa06dc0db1de905060a08ef68307343c68d8cf103062b8c0e4c28920f907160088e16833312d43b2418d9a66079c78f41838306346c67891951a61060e0de8141169e3a5a098ccfb037a3ab206dcf05037a34ba05accd9037a390a044c35f01150046315801114ed018666a81c71c65017e0ec8cde806709bc4db40118bb617642ea80110066121c9be936b015a018405a8b0b0c8e017a030c011006617542ec937d0bb64dac24380ad0e0624bc4dc8f8100c2217c09889eb07ce036c04483d106b629bc0e88a10806718b40ed88d2802318b40ed85d70022060c019870f11a9060e008862d0bb617642ea85d70c5616c4243937d26d600243878b331f46060411b811d055e2c044f64011801218b40ed88d30bb2175453c8a4725062a5420b801124ad06060c086950d0e3aac0ec8d00830306040d681c71a29060677581d91a4105a6295888108c9034e23280ef0bb2034a06dca79125e25c44dc875d148d02de05b80db19aa075c66e40db830e036a0aacdb31b6a061c6624141837a0764783413b9a7a3c740c381d9038e3cdc77f90e51e25036e71c81d901b504be69d81c71e21047e0a08a72820f486c8ad8ccb1f2d037e06f81ad038e346206fcd2903b23bba054c0a91e1234cc0de8ef88183337c71d81bd1c9102fe6fb935d005a343a054c0a91dda071c68b40a983b202a205dc1d319b102de06d8cd881673c6c78293571bcd029e0f081f08147028c0538e39035a391a053c1d7038638ca051ce431c6a06ec72a40859a6e06f47864061849e0aec3d04037850a18f427084dd1bc5006605080fb003203e2003c009002e001c01b87e906c2018400280b70b06028c042822b0496090c2d88613011a025c5bd8212810b001c01b92c90206002401b87e9000e32e411780848147002401b87e9000e005c0308005016e040c3f4882b221e021607e80ff160227aa030c7e90206018414780de80c30d8437a882b1fa60c941248061012e021420590110395021684e86f4806f00dc00483d106c23e6c854808324de001c042813b213a29cc37a8825000a05540558b1f058e1a244cf87191295021600480370ac20f441b083f31f3642a4041926f06b60f6c00b80070356) (ReplayFast.packedGroup 6 0x294047402b83c6006c00081cb016645ec11b8b01055e27aa00dc0a5000205f40a680ef00764cfc0f18a730056029c00d80370f3e050a00dc6f500be038c0ae83591ed2006c0d7885d067200f2053c0a501de072c059802b000205f40a6847f14e600ec99f81e300e6036405386f500be038c0ae83591ed24a6c0d7885d225600f2053c0d9000200dc053815b23aa1dbc06083d51fc5029e000816280bf029c715402b800202940a6847f007603bc99f81e3039602cc05780c7005603f402f84ff0476006a015c17d000201cc052814d007603bc99f81e308fe072c05980af018200ac05d80c70196033e58088a8819707d40d781b100d23f5a060c2af013e056c1188280815f05f405280ef039602cc01581d303ae00040a68a7300764cfc0f18073265643fc06b80bb002a227446180af055e4a6c0fa9278815f0adc4428873015e22aa05dc94d022e043c0e08cbc814b05f40008073014a0004995841c814b05f48ad90752301026e02a809a80a302a4002801700dd012e02580508033016c00c407583be050404e90390dea07f40cd81a500e61a84301807501fa121c04680810202217405240b180ba05040429075016d029e25086af2215015602a81c7030e391a050c15f016d026e72180bb1ca901be6468dc880cb2c5c6ea40619b9637440e18dcc80bf019407c4009a60641a407c92490011015666e81c319ad013e0ed8a768097013c030400b8016077c02e80550122092c8e8804a806b00d42054055812201740a0821903be03cc02a80608017077c02e800b23a2017a005c00b00ba0694094847f00aa0504037821900c101be0d2804b80ba05040dd400b834a04a406581a3024e06740ef814100ba017c99f85c50816002c1ac86f7048a47bc42986a30156040c0258deb1b8a3d0c6a081051d15017e0d2805d00aa05040fc806080ab01740a081f901220174027c1d9035a335a005c00b00a61a4434a811b19fe071c758805522b500e602e8091009e046c09391e903660174027811b0d0600d401c4055824e47a4037404f80ba024434190af00f6181407980548017002c66f81c71cad002e0058e48804b07940798aa90251002e005805f1cad002e012804f1c76002c0428f3503aa3c8a005ce3b20ea1e4c00581f1267d013e0128d151a7e06dc30285d915722e6c83a87931fba0c640f3800b19ea330420581e1040e11e469781c51966042457b809b1642350a012c0a11a2a009469d817b1a5d009605381e123a233b42e384f1199a13bc73884eb03ce135455c8b9b21d632cc7ee802519ea0a5c3cb8fed03f60b940278d45219e05e2053c85319ea13dc660882f212a456c6668e711a860cb414c8a2b020e27aa050c1871cad016620e8059083502160a081df0406107402cc5b103fd012e0cc8d27030e3c2a019c001028207e40198091010900ce000814103f2030401a92490816051c00881491f46085406785e71ca2397c0a981c31e7e3b240198e8c8003024400040498d420842000c001024d00ae0b081508003029c0e58129014211fc0db80b1043a03bc00086830d3e00ac0248e45038e394a024c1031a5633f469d8d3d1a3a18cc2fa80e70fea20cc024867119e60a248cf402b805606dc10e8cd9039e390a015c1b7043a07540e08cd68003029c09481b70392079c10e80ef016211fc05080d9020642bc03d8607027e08ec0c180e5051200ac104816f0002012c0ea81c11a4633a4690868f05ad012e1048df70096073c02c8cf08057029c09481b7043a03bc03d8607215e11fc081813b025e3ad46958f1b1d3237dc015826f25c104be09480a7036e0874067847f025d060e0538129036e0874077807b0c0e42bc06781c903ce11fc664816f0276394c097c161025e060c1378ceb038e3a120c1c68f136d05be081820902de37dc02581cf1a6233c420a8d2e8097040c7828d1b1e0e012c74b416f83aa07040b78d2319d2105469040a7814e060c047421d8392079c0fc41818c0a01ea060c1df039501560c0802d0182060402a41bb83f206ca0dac1bb043a1a340da41bb9d5a06ec754421d9dee1a347544219a2c6114c093403fa67e043401f81b0822b03f40b981631ae636646c7834d1b5500a60148ff6814b035c052821482274cf48934041849201041254111822604546b681111a65045608b81151969044e6b48ebd0226340a06ac0950142049a047c0d51c6e39140d68e528013023c004416982d2002210bc4c90011067e0cf8008840f081c0044195832a002202bc057001104f609e8008842b37b40044087810e002209cc1390011051e0a38008829305240044145828a0022099c1330011084e58c800883c7078c004410182020022108ca650011083e4b38008841b49bc004420595aa0022101d2e300110806846800883fb488400441f7a2d600220f8d09d001107b67e2800883cf160c00441e58b2e00220f0c5190011077e293800883af1c6c00441d38e4200220e6c71f0011072e2d180088393167400441c58b3600220dec599001106de2b180088353495c00440d581aa390c0db8e3481ab070406a8e3280f302440d4406f8012160c09480cb024e1a0c0d9806f08fe11e42d885b30236316c03c41b9897649220dac1bb1e0d048600485630c0204820ccc1c303a634d20c6c525001106261e78f548133157c0da87771ebe))) (q (q (ReplayFast.packedGroup 6 0x160a0805d22ce02440d281a103be003c0869039216a0184040916714e647440048517003a0274002401d89ca36c471380291c99003e04881f700b601340f4836f16720034003800302fa008c039800f023a00740ef872501a645040f6401d809a2ce40038003001e1bcc0be8a73004607f48b386f51539003e001804d03ee016c0f48b39000e003407d80c7018a1994392400d801a003c0268b38801f072c0ef817d012229cc006815f003a40e404e800e803b06dc0e5815f00ba0524001848522f6028c090818e801b003400180930065004e0288a72801b05f40e58097042e025c00681df0026027481c80f4802729cc007c065000900360038a730006036c09880210055001e1b0800707e5002e0648978800f002c007800700ba077c0be8003039a00b402c80130336026c99f80dd268e1ae40068cb1003a198c72d401382fa001c0ef805d005a01640058a73005e40e404e8012805f05f400381df00ba0d8401680590216026a016c00700ba05f4001802502be001c001805d004a066c0be800b14e6028c06d8013802611ca012c04b030202da00ec00b00250066058809a80170d84003805d00a6002c00781df02fa000c1f988a7012200bc093802508a605d40b9802c801f0f441068019001e004e001800700ba013c0094019803a001c00c8357258e49d410d819b128900761e8800700ba000c03d90af0c0e3e4c93a4019800e077c00c91a10db100660be80070dea003c8d080191e66034400b8ebc8033001c0ef800f0cc6005c70b400f800e01740ef817d0006002c03b8139234202e40b6805303ca06fc0078b31003200e40dc812300f63f7c0da8e5480331b6437a80ab02fe3cca00ad167026d004e0be88db00e6007443e40078026001c04888d2800f06dc0e48003003203fc00a83a722ee001c0b98e1e802b004c1b08091009a006407e8bb102fa01cc99580150dea3f3c018803f21ed00c60098361003200ec00a8091009a03f45d88031036e1504130800301fe0f6c0c9803d0c06045201ec01306c205f400a86f50672006401d8091009a03f45d88031036e15041308003017d005600983610122013400c80fd176200c40be807301ae005401e87d90312065401fc097046e04da01ec01306c20fcc048804d003203f45d8803102fa01cc06b8015265600ec53981cd035601b40b2884b08462f14107401986c20fcc0be8a73039a000c1e88f9b07d60dcc0788019042216ec09186f100da004c1b083f3039a3e6c0018019042215040f685df107a16ec0be81230de214fc2a180911762015c026803c803305f41e8801306c20fac1b980f123820fcc026853f012229cc0e68073000602b404f90ab1f463e9403686d70326442c5088019125d00f694687d88027004c410817d00263f2c077401382fa000c01f803d00260f3c1ab87b1006e06c403991dd0312181c03d818d029e0592009c03f02fa0d8401b803d0396000c009807b215e181c03881731c3e001c0688f151a8e073c79c401386c206c40d7813502fa00dc039818d029e004c8d08164807b05f437a835722ee06c40d783a70672477401e403f8c0a05f41b08047035d00ee1ae8037007e00ec00180ff040a058c6c3403f800605ca01dd0e301f90076469920b0006073453b8a7901d2157c1d189710076284400e8a2b26ca01dc4dc8b6d13d500761e6855f155a007458d886701320d1c09289b88077000c53b80e912e213548ee835d23821bd451580ff02e61bac0768c44806f021c000401380ba021c01b808700e601741028097036204d40c8806b00d2074c02e846503620814043840300260b9407f816302e6330c6cc8dad103a364201bc16b01ed008637a80050186034200cc2e514de07443be88610085000e0018019033e291a001c0190076017c00c80550092020c02e8003012e18bc01b806f00fa01041a380208007006402e8003068e025c317803f006d000e001806f8032017404b862f006e0d6401fc04100f9000e02a804900ea0064041805d012e18bc01b807d00820d7c03780190c5e025c01b805d00fa01041af86d900aa0124001811108fe00fc351407582e20062037c365072a0e4497d890a80432b5c2be80cd0041017e00c805d02d501560be8a728093234c00c809500ba0244993817d0c5e00dc03e80bd108500fe33486148077075c10940378032017404b820a80370d7c5674019806e006c00c81cb007600fc02480ee807f08fc09b403b82fa459c0be88530036000400c84f7083a106c8ad82291962033a01bc03b006e05f483a9167008100de00d8137006e00ee0be801b01c2006c0474037803605140e58019007e1a847fe401b80324a64469817d14e6006c00c801703be2ebc0cd802b1c2a385c04e81ad2072384a015c06f0009006e0be9075006d006600d80910031006e00d81df00564d1c02a40198036077c01593470076012c00d81a503be00ac0868237033605f40f9807500be0d0400c405f833606940be80b300ea0abc0ab4055809600ee015817d20e900ae015801b006f05f404280a08057006c0ef817d014600ec33f840b23a20274002802b1c9a390c6fa8055034a066c0d08e2700c236c4014c329005100ae00d80a302fa077c01d840b013a001433f8a7309ca01840cd819700aa055472a8e5b07f6336200dc0a5026e006c018802b267e) (ReplayFast.packedGroup 4 0x406a8127004e0014048800101aa049c01b8095000e000c0068079001e0a0c0a5830100ce119423f91390401003e0028001012a00440488127001e00140068091000202d4008808b006e08ec00381270206000c440801314aa1bd458a82351ce2332400a8a9d14a1005634a8df7003e34d2009c00515c9004600281eb00010036002800103d60032007c47f02d10036002803704760044000862906be0d64048812700c601fc04a854d02ce072c1a38103000e000c09987250dea013494081690322108c044847f0256056458a8e7103163e9436d800d0d2a37bc7618ed1182a341474881191d6500360028df71b863c840758f32800b003402e80030022003c0ce800503be004c8e881848027000c02e80050049003e00181df00ba00140068011001e036c0c081310282004a007c0350049003602e8019000b066c002400b80aa0024001800b035e069c02e80250162435404d400b89aa0d1c1ac800d0152002c1b187cd1eb6047a004c097001100360038a46801300240be91668013001409e80090006036c00a4009800a04f40f740058122003c00680030282077c02e81e5037a014c8b38005014601ec04680810b724b640048fe7208212aa004c00300ba02440a09167001a0014051823701b602cc157814114e600ac58080171149)) (q (ReplayFast.packedGroup 3 0x1f34581800912024b0c43b40098002003c3e6800d11860f34002857519320d1c0058ac710da1e1400481dc8017000400688c3001e1f3464c834703ce29cc82786e100161e14436926b112622d2005c001001a000c46f83cd009a15d4005400f8002003400188df079a01342ba8010801b00041e6804d0aea0034523800f00263092007c001001a291c16481e714e6413c1e68073009a15d448b800f00271f34008cf5b001707740b3800a801f00040f380730a864cb40898391008a243a006c00314ed00260b38009035d00060028007000608040028001012203bc03e803702ee04b406f801b1f960912000c0050122) (ReplayFast.packedGroup 1 0x8005035100060038001009a25c2000c0010012000c026816302e645f2004c00103ce01cc0018a73001a230c46f904f001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28540 : (runProg 6 (evenMask 217) (s28540,get4 s28540 0) p28540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h60 h64 h76 h80 h88 h102 h103 h104 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u84 := (R (R (R (R (R Z5394 u20 20) u39 39) u60 60) u103 103) u124 124)
  have u63 := (R (R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124) u127 127)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s28540 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z921 84),(R (R Z5600 u39 39) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z6462 u88 88) u104 104),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2602 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z4764,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1143 u88 88),(R (R Z5850 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u102 Z1970 102),(R Z6624 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7524,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5099 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1345,Z6116,Z1345,Z1345⟩,⟨Z2237,(R Z6825 u88 88),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7769 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z5310 u60 60) u124 124),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1493 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z970 84),Z5659,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1815 u97 97),Z6500,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R (R Z7431 u16 16) u80 80) u88 88),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4815,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,Z5980,Z1186,Z1186⟩,⟨(R u109 Z2115 109),Z6680,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2877,(R Z7610 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5141,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1364,Z6158,Z1364,Z1364⟩,⟨(R u76 Z2275 76),Z6851,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3310,(R Z7801 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u76 Z606 76),Z5452,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1509 29),(R (R Z6340 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7147 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5725 u39 39) u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1832,Z6544,Z1832,Z1832⟩,⟨Z2736,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2736,Z2736⟩⟩,⟨⟨(R u102 Z277 102),Z4855,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1211,Z6020,Z1211,Z1211⟩,⟨Z2177,Z6743,Z2177,Z2177⟩,⟨Z2964,(R (R (R Z7666 u64 64) u88 88) u104 104),Z2964,Z2964⟩⟩,⟨⟨Z476,Z5208,Z476,Z476⟩,⟨Z1410,Z6208,Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z6872,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3331,(R Z7839 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5496 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6380,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2523 49),(R Z7267 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1091 u81 81),(R (R Z5766 u39 39) u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1864,Z6580,Z1864,Z1864⟩,⟨(R u102 Z2777 102),(R (R Z7468 u16 16) u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z314,(R (R Z4901 u60 60) u124 124),Z314,Z314⟩,⟨(R u93 Z1293 93),(R Z6072 u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,(R (R Z6789 u16 16) u80 80),Z2199,Z2199⟩,⟨Z2999,(R Z7707 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z504,Z5264,Z504,Z504⟩,⟨(R u84 (R u76 Z1456 76) 84),Z6260,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2356 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3395⟩,⟨⟨Z750,(R (R Z5543 u39 39) u103 103),Z750,Z750⟩,⟨(R (R Z1629 u16 16) u64 64),Z6424,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R Z7354 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3735,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z926,Z5613,Z926,Z926⟩,⟨(R u102 Z1756 102),(R Z6472 u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2612 113),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4773,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1148,(R (R Z5863 u60 60) u124 124),Z1148,Z1148⟩,⟨(R (R u102 Z1974 102) u104 104),Z6636,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2844,Z7552,Z2844,Z2844⟩⟩,⟨⟨Z357,(R (R Z5112 u60 60) u124 124),Z357,Z357⟩,⟨Z1350,Z6130,Z1350,Z1350⟩,⟨Z2241,Z6830,Z2241,Z2241⟩,⟨(R Z3183 u61 61),(R Z7773 u104 104),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z554,(R (R Z5423 u39 39) u103 103),Z554,Z554⟩,⟨(R u93 Z1497 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R (R Z7079 u16 16) u80 80),Z2435,Z2435⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z981,(R (R Z5683 u39 39) u103 103),Z981,Z981⟩,⟨Z1820,Z6508,Z1820,Z1820⟩,⟨(R u84 Z2664 84),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4823 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1194,Z5988,Z1194,Z1194⟩,⟨(R u109 Z2128 109),Z6696,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,(R (R Z7644 u88 88) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5155,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1370,Z6178,Z1370,Z1370⟩,⟨(R u76 Z2283 76),(R Z6855 u64 64),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3314 u127 127),(R Z7808 u104 104),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z5461 u60 60) u124 124),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1529 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2491 49),(R (R Z7151 u64 64) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5730 u39 39) u103 103),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1836,Z6554,Z1836,Z1836⟩,⟨Z2752,(R (R Z7456 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z284,Z4864,Z284,Z284⟩,⟨Z1221,Z6034,Z1221,Z1221⟩,⟨Z2183,Z6766,Z2183,Z2183⟩,⟨Z2979,(R (R Z7677 u64 64) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z486 76),Z5218,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1414,Z6224,Z1414,Z1414⟩,⟨(R u109 Z2323 109),(R Z6883 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3351⟩,⟨⟨(R Z695 u16 16),(R (R Z5506 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),Z6392,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1099,(R (R Z5786 u60 60) u124 124),Z1099,Z1099⟩,⟨(R Z1869 u104 104),Z6592,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2787,(R (R Z7475 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z328,Z5066,Z328,Z328⟩,⟨Z1310,Z6080,Z1310,Z1310⟩,⟨Z2215,Z6797,Z2215,Z2215⟩,⟨(R u63 Z3017 63),(R Z7733 u104 104),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z524,Z5270,Z524,Z524⟩,⟨(R u29 Z1474 29),Z6268,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6979 u88 88),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3417⟩,⟨⟨(R Z773 u80 80),(R (R Z5562 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1645,Z6434,Z1645,Z1645⟩,⟨Z2575,(R Z7375 u104 104),Z2575,Z2575⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6482 u88 88),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2616 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4799,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1155,Z5956,Z1155,Z1155⟩,⟨Z2048,Z6648,Z2048,Z2048⟩,⟨Z2852,(R Z7576 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z365,Z5123,Z365,Z365⟩,⟨Z1355,(R Z6138 u104 104),Z1355,Z1355⟩,⟨Z2247,Z6841,Z2247,Z2247⟩,⟨Z3208,Z7777,Z3208,Z3208⟩⟩,⟨⟨Z564,(R (R Z5435 u39 39) u103 103),Z564,Z564⟩,⟨(R u29 Z1501 29),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7103,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1019 84),Z5694,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1824,Z6524,Z1824,Z1824⟩,⟨(R Z2675 u124 124),(R (R Z7442 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z255,Z4834,Z255,Z255⟩,⟨(R Z1198 u88 88),(R Z5998 u104 104),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2151,(R (R Z6716 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u113 Z2927 113),(R Z7654 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z5170 u39 39) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1383,(R Z6186 u88 88),Z1383,Z1383⟩,⟨(R u45 Z2301 45),(R Z6859 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3319,(R (R Z7814 u64 64) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5469,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1533 93),Z6358,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1050 29),(R (R Z5740 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1847,Z6562,Z1847,Z1847⟩,⟨(R u102 Z2768 102),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4879 u39 39) u103 103),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u29 Z1255 29),Z6048,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2187,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2187,Z2187⟩,⟨Z2991,(R Z7685 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z495,(R (R Z5232 u60 60) u124 124),Z495,Z495⟩,⟨(R u84 Z1441 84),Z6242,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2328 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3359⟩,⟨⟨(R Z719 u80 80),(R (R Z5524 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1581 93),(R Z6404 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4753,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1111,(R (R Z5821 u39 39) u103 103),Z1111,Z1111⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z6604 u104 104),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R Z2810 u39 39),(R (R Z7481 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z334,Z5088,Z334,Z334⟩,⟨Z1322,Z6092,Z1322,Z1322⟩,⟨Z2224,(R Z6810 u104 104),Z2224,Z2224⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7741 u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z531,(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),Z531,Z531⟩,⟨(R u93 Z1485 93),Z6278,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z7045 u104 104),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3427⟩,⟨⟨Z900,(R (R Z5569 u60 60) u124 124),Z900,Z900⟩,⟨(R (R Z1656 u80 80) u88 88),Z6442,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨(R Z962 u17 17),(R (R Z5647 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1800,(R Z6488 u88 88),Z1800,Z1800⟩,⟨(R Z2649 u60 60),(R (R (R Z7427 u16 16) u80 80) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z194,Z4806,Z194,Z194⟩,⟨Z1167,(R (R Z5972 u16 16) u80 80),Z1167,Z1167⟩,⟨(R (R Z2054 u38 38) u39 39),Z6664,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R Z2864 u64 64),(R Z7605 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z377 u16 16),Z5131,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1359,Z6148,Z1359,Z1359⟩,⟨Z2269,(R Z6847 u64 64),Z2269,Z2269⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7797 u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u76 Z599 76),Z5443,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1505 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2473,Z7124,Z2473,Z2473⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1029 84),(R (R Z5702 u60 60) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1828,Z6536,Z1828,Z1828⟩,⟨(R u113 Z2713 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4846 u60 60) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1204,Z6012,Z1204,Z1204⟩,⟨Z2159,(R (R Z6733 u16 16) u80 80),Z2159,Z2159⟩,⟨Z2942,(R (R Z7662 u88 88) u104 104),Z2942,Z2942⟩⟩,⟨⟨Z455,Z5181,Z455,Z455⟩,⟨Z1406,Z6196,Z1406,Z1406⟩,⟨(R u109 Z2315 109),Z6863,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,Z7828,Z3325,Z3325⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1553,Z6368,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),(R (R Z5750 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,(R Z6572 u104 104),Z1854,Z1854⟩,⟨Z2773,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2773,Z2773⟩⟩,⟨⟨Z300,Z4887,Z300,Z300⟩,⟨(R u93 Z1281 93),Z6064,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2192,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2192,Z2192⟩,⟨(R Z2995 u124 124),(R Z7689 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z5255 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z6252,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u45 Z2333 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3380⟩,⟨⟨(R Z745 u16 16),(R (R Z5534 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),Z6414,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),(R Z7324 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4757,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1119,(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),Z1119,Z1119⟩,⟨(R u102 Z1957 102),(R Z6614 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2835 u127 127),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z348 u103 103),Z5092,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1330,Z6108,Z1330,Z1330⟩,⟨Z2232,(R Z6820 u88 88),Z2232,Z2232⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7745 u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z5300 u60 60) u124 124),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1489 93),Z6288,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7069 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3454⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5584 u60 60) u124 124),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1733 u33 33) u38 38),(R Z6454 u88 88),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R u49 Z2589 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z922 84),(R (R Z5605 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u102 Z1749 102),(R (R Z6464 u88 88) u104 104),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2603 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4765 u60 60) u124 124),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1144 u88 88),(R (R Z5854 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z6628 u64 64) u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2840,Z7525,Z2840,Z2840⟩⟩,⟨⟨Z353,Z5100,Z353,Z353⟩,⟨Z1347,Z6118,Z1347,Z1347⟩,⟨Z2238,(R Z6826 u88 88),Z2238,Z2238⟩,⟨Z3158,(R Z7770 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z547 76),Z5419,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1494 93),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z971 84),(R (R Z5660 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6502 u104 104),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4816,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1190,(R Z5982 u88 88),Z1190,Z1190⟩,⟨(R u109 Z2116 109),Z6690,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7634 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5145 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1365,Z6162,Z1365,Z1365⟩,⟨(R u76 Z2277 76),Z6852,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7803 u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z5456 u39 39) u103 103),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1510 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7148 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3527⟩⟩,⟨⟨⟨Z87,Z3849,Z87,Z87⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5727 u39 39) u103 103),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1833,Z6546,Z1833,Z1833⟩,⟨Z2743,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2743,Z2743⟩⟩,⟨⟨Z281,(R (R Z4856 u60 60) u124 124),Z281,Z281⟩,⟨Z1215,Z6024,Z1215,Z1215⟩,⟨Z2178,Z6744,Z2178,Z2178⟩,⟨Z2965,(R Z7671 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z477,Z5211,Z477,Z477⟩,⟨Z1411,Z6216,Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z6874,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,Z7840,Z3333,Z3333⟩⟩,⟨⟨Z671,(R (R Z5500 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1564 29),Z6384,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),(R Z7270 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R (R Z5771 u60 60) u124 124),Z1095,Z1095⟩,⟨(R Z1865 u104 104),Z6584,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u102 Z2779 102),(R (R Z7470 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z317,Z5061,Z317,Z317⟩,⟨(R u93 Z1299 93),Z6074,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2205,(R (R Z6790 u16 16) u80 80),Z2205,Z2205⟩,⟨(R u63 Z3011 63),(R Z7708 u104 104),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z505,(R (R Z5265 u60 60) u124 124),Z505,Z505⟩,⟨(R u29 Z1468 29),(R Z6262 u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6947 u88 88),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3399⟩,⟨⟨Z768,(R (R Z5548 u60 60) u124 124),Z768,Z768⟩,⟨(R (R Z1630 u16 16) u64 64),Z6426,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R Z7362 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,(R (R Z5614 u60 60) u124 124),Z927,Z927⟩,⟨(R Z1762 u97 97),(R Z6476 u88 88),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2613 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z180,Z4774,Z180,Z180⟩,⟨Z1149,(R (R Z5866 u60 60) u124 124),Z1149,Z1149⟩,⟨(R u102 Z1975 102),Z6638,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2846,Z7555,Z2846,Z2846⟩⟩,⟨⟨Z359,Z5115,Z359,Z359⟩,⟨Z1351,Z6132,Z1351,Z1351⟩,⟨Z2242,(R Z6831 u104 104),Z2242,Z2242⟩,⟨Z3195,(R Z7774 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z555,Z5424,Z555,Z555⟩,⟨(R u93 Z1498 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2456 u64 64),(R (R Z7080 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3797,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z988 u81 81),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1821,Z6512,Z1821,Z1821⟩,⟨(R u84 Z2667 84),(R (R Z7438 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z244,Z4824,Z244,Z244⟩,⟨(R Z1195 u88 88),Z5990,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2133 u97 97),Z6704,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2895 49),(R Z7648 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z406,(R (R Z5165 u39 39) u103 103),Z406,Z406⟩,⟨Z1376,Z6180,Z1376,Z1376⟩,⟨(R u76 Z2286 76),(R Z6856 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7809 u104 104),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5462,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1530 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2495 49),Z7159,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3855,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5735 u60 60) u124 124),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1837,Z6556,Z1837,Z1837⟩,⟨(R Z2757 u38 38),(R (R Z7457 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4865 u60 60) u124 124),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1223 u20 20),Z6038,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2184,Z6770,Z2184,Z2184⟩,⟨Z2982,(R Z7678 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z5219 u60 60) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z6228,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2324 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3352⟩,⟨⟨Z696,(R (R Z5518 u60 60) u124 124),Z696,Z696⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6394,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2528 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1105,(R (R Z5817 u39 39) u103 103),Z1105,Z1105⟩,⟨(R Z1870 u104 104),Z6594,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u63 Z2796 63),(R (R Z7476 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z329,Z5067,Z329,Z329⟩,⟨Z1316,Z6086,Z1316,Z1316⟩,⟨Z2217,Z6799,Z2217,Z2217⟩,⟨(R u63 Z3018 63),Z7736,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z525,(R (R Z5274 u60 60) u124 124),Z525,Z525⟩,⟨(R u29 Z1477 29),Z6270,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z6987,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3420⟩,⟨⟨(R Z774 u80 80),(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6436,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z7386,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5635 u60 60) u124 124),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6484 u88 88),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2617 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z185 76),Z4802,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1158,Z5958,Z1158,Z1158⟩,⟨Z2049,Z6656,Z2049,Z2049⟩,⟨Z2853,(R Z7580 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z366,(R (R Z5124 u60 60) u124 124),Z366,Z366⟩,⟨Z1356,(R Z6140 u104 104),Z1356,Z1356⟩,⟨Z2253,Z6842,Z2253,Z2253⟩,⟨Z3209,Z7778,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z593 76),Z5439,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1502 29),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7114 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1023 84),(R (R Z5695 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1825,Z6528,Z1825,Z1825⟩,⟨(R u49 Z2682 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z261,(R (R Z4835 u60 60) u124 124),Z261,Z261⟩,⟨(R Z1199 u88 88),(R Z6000 u104 104),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2152,Z6726,Z2152,Z2152⟩,⟨(R u113 Z2928 113),(R Z7658 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z429,(R (R Z5175 u60 60) u124 124),Z429,Z429⟩,⟨Z1386,(R Z6188 u88 88),Z1386,Z1386⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6860 u104 104),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3320,(R Z7815 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z618,(R (R Z5470 u60 60) u124 124),Z618,Z618⟩,⟨(R u93 Z1534 93),Z6360,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1051 29),Z5741,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1848,Z6564,Z1848,Z1848⟩,⟨(R u102 Z2770 102),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R (R Z4880 u39 39) u60 60) u103 103) u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u29 Z1260 29),Z6050,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2188,(R (R Z6782 u16 16) u80 80),Z2188,Z2188⟩,⟨Z2992,(R (R Z7686 u64 64) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z496 76),Z5237,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1442 76),Z6244,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2329,(R (R Z6935 u16 16) u80 80),Z2329,Z2329⟩,Z3372⟩,⟨⟨(R Z720 u80 80),Z5526,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1582 93),Z6408,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2532 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4754,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1114,(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),Z1114,Z1114⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z6606 u104 104),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2817,(R (R Z7484 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z340,Z5089,Z340,Z340⟩,⟨Z1323,Z6094,Z1323,Z1323⟩,⟨Z2225,Z6811,Z2225,Z2225⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7742 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z5290 u39 39) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1486 93),Z6280,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),Z7049,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3430⟩,⟨⟨Z901,(R (R Z5574 u60 60) u124 124),Z901,Z901⟩,⟨(R (R Z1657 u80 80) u88 88),Z6444,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z967 84),(R (R Z5650 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6494,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4809,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1169,Z5974,Z1169,Z1169⟩,⟨Z2083,Z6666,Z2083,Z2083⟩,⟨Z2867,(R Z7607 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z5135 u60 60) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1360,Z6152,Z1360,Z1360⟩,⟨Z2270,(R Z6848 u104 104),Z2270,Z2270⟩,⟨Z3304,(R Z7798 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z5446 u39 39) u103 103),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1506 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2482 u104 104),(R Z7129 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1030 84),(R (R Z5705 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1829,(R Z6538 u104 104),Z1829,Z1829⟩,⟨(R u113 Z2720 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4847,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1205,Z6014,Z1205,Z1205⟩,⟨Z2164,Z6735,Z2164,Z2164⟩,⟨Z2946,(R (R Z7663 u88 88) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z459,(R (R Z5184 u60 60) u124 124),Z459,Z459⟩,⟨Z1407,Z6198,Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z6864,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3327,(R Z7831 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5486 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z6374,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R (R Z5762 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,Z6574,Z1858,Z1858⟩,⟨(R u102 Z2774 102),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z302,(R (R Z4891 u60 60) u124 124),Z302,Z302⟩,⟨(R u93 Z1286 93),Z6066,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2193,(R (R Z6786 u16 16) u80 80),Z2193,Z2193⟩,⟨(R Z2996 u124 124),(R Z7697 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z500 76),Z5256,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u84 Z1450 84),Z6254,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2335 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3382⟩,⟨⟨(R Z746 u16 16),Z5535,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1606,Z6416,Z1606,Z1606⟩,⟨(R u113 Z2552 113),(R (R Z7335 u88 88) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4758,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1139,(R (R Z5840 u60 60) u124 124),Z1139,Z1139⟩,⟨(R u102 Z1967 102),(R Z6616 u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2836 u103 103),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z5094 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1332,(R (R Z6110 u16 16) u80 80),Z1332,Z1332⟩,⟨Z2233,(R (R Z6821 u88 88) u104 104),Z2233,Z2233⟩,⟨(R Z3051 u127 127),(R (R Z7747 u64 64) u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z5304 u60 60) u124 124),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1490 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3456⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5588,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1734 u33 33) u38 38),(R Z6456 u88 88),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u49 Z2590 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3729,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z923 84),(R (R Z5609 u39 39) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u102 Z1751 102),(R Z6468 u88 88),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2604 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4769,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1145 u88 88),(R (R Z5857 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6630,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2841,Z7532,Z2841,Z2841⟩⟩,⟨⟨Z354,Z5104,Z354,Z354⟩,⟨Z1348,(R Z6122 u88 88),Z1348,Z1348⟩,⟨Z2239,(R Z6827 u88 88),Z2239,Z2239⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7771 u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z548 76),Z5420,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1495 93),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z979,Z5661,Z979,Z979⟩,⟨Z1818,(R Z6504 u104 104),Z1818,Z1818⟩,⟨Z2660,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4818 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1191,(R Z5984 u88 88),Z1191,Z1191⟩,⟨(R u109 Z2121 109),Z6692,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7635 u88 88) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5146,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1368,Z6172,Z1368,Z1368⟩,⟨Z2279,Z6853,Z2279,Z2279⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7804 u104 104),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z611 76),Z5457,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1527 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7149 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3528⟩⟩,⟨⟨⟨Z88,Z3850,Z88,Z88⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5728 u39 39) u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1834,Z6548,Z1834,Z1834⟩,⟨Z2745,(R (R Z7454 u16 16) u80 80),Z2745,Z2745⟩⟩,⟨⟨(R u102 Z282 102),Z4857,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1216,(R Z6026 u64 64),Z1216,Z1216⟩,⟨Z2179,(R (R Z6749 u16 16) u80 80),Z2179,Z2179⟩,⟨(R Z2970 u60 60),(R Z7673 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z478,Z5212,Z478,Z478⟩,⟨Z1412,Z6218,Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z6875,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3337,(R Z7845 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5503 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),Z6386,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),Z7281,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,(R (R Z5776 u60 60) u124 124),Z1096,Z1096⟩,⟨(R Z1866 u104 104),Z6586,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u102 Z2780 102),(R (R Z7472 u16 16) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z321,Z5062,Z321,Z321⟩,⟨Z1307,Z6076,Z1307,Z1307⟩,⟨Z2209,(R (R Z6791 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u63 Z3012 63),(R Z7709 u104 104),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z510,Z5266,Z510,Z510⟩,⟨(R u29 Z1469 29),(R Z6264 u104 104),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),Z6948,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3408⟩,⟨⟨(R Z771 u80 80),(R (R Z5559 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6428,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R Z7370 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z934 u81 81),(R (R Z5626 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1765,(R Z6478 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z4781 u60 60) u124 124),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1152,(R (R Z5869 u60 60) u124 124),Z1152,Z1152⟩,⟨(R (R u102 Z1976 102) u104 104),Z6640,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2847,(R Z7556 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z360,Z5117,Z360,Z360⟩,⟨Z1353,Z6134,Z1353,Z1353⟩,⟨Z2243,Z6837,Z2243,Z2243⟩,⟨Z3205,(R (R Z7775 u64 64) u104 104),Z3205,Z3205⟩⟩,⟨⟨Z556,Z5427,Z556,Z556⟩,⟨(R u93 Z1499 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2457 u16 16),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),(R (R Z5690 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1822,Z6518,Z1822,Z1822⟩,⟨(R u84 Z2670 84),(R (R Z7439 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z247,Z4828,Z247,Z247⟩,⟨(R Z1196 u88 88),Z5994,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2136,(R Z6709 u64 64),Z2136,Z2136⟩,⟨(R u49 Z2908 49),(R (R Z7652 u88 88) u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5168 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,Z6182,Z1380,Z1380⟩,⟨(R Z2289 u124 124),(R Z6857 u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3316 u124 124),(R (R Z7811 u64 64) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z5465 u39 39) u103 103),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1531 93),Z6350,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2496 49),Z7168,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3857,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,Z5736,Z1042,Z1042⟩,⟨Z1838,Z6558,Z1838,Z1838⟩,⟨(R u102 Z2763 102),(R (R Z7458 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u102 Z288 102),Z4866,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1224 u20 20),(R (R Z6042 u16 16) u80 80),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2185,Z6774,Z2185,Z2185⟩,⟨Z2989,(R Z7683 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z489 76),Z5224,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z6236 u16 16) u80 80),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2325 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3353⟩,⟨⟨Z714,Z5521,Z714,Z714⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6396,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2529 49),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,(R (R Z5819 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1871,Z6596,Z1871,Z1871⟩,⟨(R u63 Z2802 63),(R (R Z7477 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z331,(R (R Z5070 u60 60) u124 124),Z331,Z331⟩,⟨Z1317,Z6088,Z1317,Z1317⟩,⟨Z2219,Z6801,Z2219,Z2219⟩,⟨(R Z3023 u60 60),Z7738,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z529,Z5275,Z529,Z529⟩,⟨(R (R u29 Z1483 29) u61 61),Z6272,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2362 109),(R Z7013 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3422⟩,⟨⟨Z776,(R (R Z5564 u39 39) u103 103),Z776,Z776⟩,⟨(R Z1654 u88 88),Z6438,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2577 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5640 u60 60) u124 124),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1789 u33 33),(R Z6485 u88 88),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2626,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u84 Z186 84),Z4803,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1160,Z5962,Z1160,Z1160⟩,⟨Z2050,Z6658,Z2050,Z2050⟩,⟨Z2856,(R Z7589 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z369,Z5127,Z369,Z369⟩,⟨Z1357,Z6144,Z1357,Z1357⟩,⟨(R (R Z2266 u12 12) u60 60),Z6843,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7792,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5440 u60 60) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1503 29),(R (R Z6324 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7115 u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1024 84),Z5696,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1826,(R Z6532 u64 64),Z1826,Z1826⟩,⟨(R u49 Z2693 49),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z264,(R (R Z4841 u39 39) u103 103),Z264,Z264⟩,⟨Z1200,Z6006,Z1200,Z1200⟩,⟨Z2156,Z6728,Z2156,Z2156⟩,⟨(R u113 Z2933 113),(R (R Z7660 u88 88) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z434 65),Z5176,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z6192,Z1394,Z1394⟩,⟨(R u109 Z2313 109),(R Z6861 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3321,Z7818,Z3321,Z3321⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5481 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1535 93),Z6362,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1065 u17 17),(R (R Z5747 u60 60) u124 124),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1852,(R Z6566 u64 64),Z1852,Z1852⟩,⟨Z2771,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4881 u39 39) u103 103),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u29 Z1261 29),(R Z6054 u88 88),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2189,(R (R Z6783 u16 16) u80 80),Z2189,Z2189⟩,⟨(R Z2993 u124 124),(R (R Z7687 u64 64) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z5239 u39 39) u103 103),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u84 Z1444 84),(R Z6246 u88 88),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2330 45),(R (R Z6937 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3373⟩,⟨⟨(R Z721 u80 80),Z5528,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1590 93),Z6410,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4755,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1116,(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),Z1116,Z1116⟩,⟨(R u109 Z1917 109),(R Z6608 u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2820,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z343,Z5090,Z343,Z343⟩,⟨Z1327,Z6102,Z1327,Z1327⟩,⟨Z2229,Z6813,Z2229,Z2229⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7743 u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z5295 u60 60) u124 124),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1487 93),Z6284,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,(R Z7060 u104 104),Z2382,Z2382⟩,Z3451⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5578 u60 60) u124 124),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6446 u64 64),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z968 84),(R (R Z5655 u39 39) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6496,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2651 u20 20),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4810 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1170,Z5976,Z1170,Z1170⟩,⟨(R u45 Z2084 45),Z6668,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2868,(R Z7608 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z380,Z5136,Z380,Z380⟩,⟨Z1362,Z6154,Z1362,Z1362⟩,⟨(R u76 Z2272 76),Z6849,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3305,(R Z7799 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u76 Z601 76),Z5448,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1507 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7137 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1031 84),(R (R Z5714 u60 60) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1830,(R Z6540 u104 104),Z1830,Z1830⟩,⟨Z2731,(R (R Z7450 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4851 u39 39) u103 103),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1209,Z6016,Z1209,Z1209⟩,⟨Z2170,Z6739,Z2170,Z2170⟩,⟨Z2952,(R (R Z7664 u88 88) u104 104),Z2952,Z2952⟩⟩,⟨⟨Z465,(R (R Z5187 u60 60) u124 124),Z465,Z465⟩,⟨Z1408,Z6200,Z1408,Z1408⟩,⟨(R u109 Z2317 109),Z6865,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,Z7833,Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5491 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z6376,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7249 u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),(R (R Z5764 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,Z6576,Z1859,Z1859⟩,⟨Z2775,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z305,(R (R Z4895 u60 60) u124 124),Z305,Z305⟩,⟨(R u93 Z1287 93),Z6068,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2197,(R (R Z6787 u16 16) u80 80),Z2197,Z2197⟩,⟨Z2997,Z7703,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z5260 u39 39) u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1451 76),Z6256,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2336 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3385⟩,⟨⟨(R Z747 u16 16),Z5538,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1627 u16 16),(R Z6418 u104 104),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2553 113),(R Z7336 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4760 u39 39) u103 103),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1140,(R (R Z5844 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u102 Z1968 102),(R Z6620 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7517,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z350 u103 103),Z5095,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1341,(R (R Z6112 u16 16) u80 80),Z1341,Z1341⟩,⟨Z2235,(R Z6822 u88 88),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7748,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z5307 u60 60) u124 124),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1491 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7072 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3458⟩,⟨⟨(R Z908 u17 17),Z5592,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1735 u33 33) u38 38),(R Z6458 u88 88),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u49 Z2591 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z924 84),Z5611,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u102 Z1755 102),(R Z6470 u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2605 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4770,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1147 u88 88),(R (R Z5860 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6632,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2843,Z7533,Z2843,Z2843⟩⟩,⟨⟨Z356,Z5111,Z356,Z356⟩,⟨Z1349,Z6126,Z1349,Z1349⟩,⟨Z2240,Z6829,Z2240,Z2240⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7772 u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z551,Z5421,Z551,Z551⟩,⟨(R u93 Z1496 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,(R (R Z5669 u60 60) u124 124),Z980,Z980⟩,⟨Z1819,Z6506,Z1819,Z1819⟩,⟨(R u84 Z2661 84),(R (R Z7435 u16 16) u80 80),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z232 65),Z4822,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,Z5986,Z1193,Z1193⟩,⟨(R u109 Z2122 109),Z6694,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7638 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5154 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1369,(R (R Z6174 u16 16) u80 80),Z1369,Z1369⟩,⟨(R u76 Z2281 76),Z6854,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7807 u64 64) u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5460,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R Z7150 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3852,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1039 84),(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1835,Z6552,Z1835,Z1835⟩,⟨Z2749,(R (R Z7455 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4860 u39 39) u103 103),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1217,Z6030,Z1217,Z1217⟩,⟨Z2182,(R Z6756 u104 104),Z2182,Z2182⟩,⟨Z2978,(R Z7674 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z5214 u39 39) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1413,Z6220,Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z6879,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3339⟩,⟨⟨(R Z694 u16 16),Z5504,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6388,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2526 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1098,(R (R Z5783 u60 60) u124 124),Z1098,Z1098⟩,⟨(R Z1867 u104 104),Z6588,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2782,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2782,Z2782⟩⟩,⟨⟨(R Z323 u39 39),Z5063,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1309,Z6078,Z1309,Z1309⟩,⟨Z2212,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2212,Z2212⟩,⟨(R u63 Z3016 63),(R Z7710 u104 104),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z512,(R (R Z5269 u39 39) u103 103),Z512,Z512⟩,⟨(R u29 Z1470 29),Z6266,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2359 109),(R Z6951 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3412⟩,⟨⟨(R Z772 u80 80),(R (R Z5560 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6432,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R Z7372 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R (R Z5627 u39 39) u103 103),Z936,Z936⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6480 u88 88),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2615 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u76 Z182 76),Z4782,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1154,Z5954,Z1154,Z1154⟩,⟨Z2047,Z6644,Z2047,Z2047⟩,⟨Z2850,(R (R Z7570 u88 88) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z363,(R (R Z5119 u39 39) u103 103),Z363,Z363⟩,⟨Z1354,Z6136,Z1354,Z1354⟩,⟨Z2244,(R Z6840 u104 104),Z2244,Z2244⟩,⟨Z3207,Z7776,Z3207,Z3207⟩⟩,⟨⟨Z557,(R (R Z5428 u60 60) u124 124),Z557,Z557⟩,⟨Z1500,(R (R Z6316 u16 16) u80 80),Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u64 64),Z7091,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3493⟩⟩,⟨⟨⟨Z61,Z3800,Z61,Z61⟩,⟨(R u84 Z1018 84),Z5691,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1823,Z6520,Z1823,Z1823⟩,⟨(R u84 Z2673 84),(R (R Z7441 u16 16) u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z249,(R (R Z4830 u39 39) u103 103),Z249,Z249⟩,⟨(R Z1197 u88 88),Z5996,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2150,(R Z6712 u64 64),Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R Z7653 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,Z6184,Z1382,Z1382⟩,⟨(R u45 Z2297 45),(R Z6858 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3317,(R Z7813 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5466,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1532 93),(R Z6354 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7188 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),Z5739,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,Z6560,Z1846,Z1846⟩,⟨Z2764,(R (R Z7459 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4876 u39 39) u103 103),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1254,Z6046,Z1254,Z1254⟩,⟨Z2186,(R (R Z6779 u16 16) u80 80),Z2186,Z2186⟩,⟨Z2990,(R (R Z7684 u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z491,Z5231,Z491,Z491⟩,⟨Z1440,Z6240,Z1440,Z1440⟩,⟨(R u109 Z2326 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3357⟩,⟨⟨(R Z718 u80 80),Z5522,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1580 93),(R Z6402 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3615⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z1108,(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),Z1108,Z1108⟩,⟨(R (R (R Z1894 u33 33) u38 38) u39 39),(R Z6602 u104 104),(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z1894 u33 33) u38 38) u39 39)⟩,⟨(R u63 Z2805 63),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z332,Z5071,Z332,Z332⟩,⟨Z1321,Z6090,Z1321,Z1321⟩,⟨Z2223,Z6809,Z2223,Z2223⟩,⟨Z3041,(R Z7740 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z530,(R (R Z5288 u39 39) u103 103),Z530,Z530⟩,⟨(R u93 Z1484 93),Z6276,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7015 u64 64) u104 104),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3424⟩,⟨⟨Z883,Z5568,Z883,Z883⟩,⟨(R Z1655 u80 80),Z6440,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2578 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3763,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5644 u60 60) u124 124),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1799,(R Z6486 u88 88),Z1799,Z1799⟩,⟨Z2628,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z4805 u39 39) u103 103),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1165,(R (R Z5970 u16 16) u80 80),Z1165,Z1165⟩,⟨(R (R Z2053 u38 38) u39 39),Z6660,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2859,(R Z7597 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z372,(R (R Z5130 u39 39) u103 103),Z372,Z372⟩,⟨Z1358,Z6146,Z1358,Z1358⟩,⟨(R (R Z2268 u12 12) u60 60),Z6845,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7796 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),Z5441,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1504 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2467,(R Z7120 u104 104),Z2467,Z2467⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3822,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1025 84),(R (R Z5699 u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1827,Z6534,Z1827,Z1827⟩,⟨(R u113 Z2708 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4842,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1203,Z6008,Z1203,Z1203⟩,⟨Z2158,Z6729,Z2158,Z2158⟩,⟨(R u113 Z2934 113),(R (R Z7661 u88 88) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5180 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z6194,Z1395,Z1395⟩,⟨(R u109 Z2314 109),(R (R Z6862 u64 64) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3323,Z7819,Z3323,Z3323⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5484 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1536 93),Z6366,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z5748,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,(R Z6570 u104 104),Z1853,Z1853⟩,⟨(R u102 Z2772 102),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z294,(R (R Z4886 u60 60) u124 124),Z294,Z294⟩,⟨(R Z1278 u17 17),Z6062,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2191,(R (R Z6784 u16 16) u80 80),Z2191,Z2191⟩,⟨(R Z2994 u124 124),Z7688,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z5244 u60 60) u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1445 76),(R Z6248 u88 88),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2332 45),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3375⟩,⟨⟨Z722,(R (R Z5529 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1591 93),Z6412,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),Z7323,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4756,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1117,(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124),Z1117,Z1117⟩,⟨(R u102 Z1956 102),(R Z6612 u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7486 u16 16) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z347,Z5091,Z347,Z347⟩,⟨Z1329,Z6106,Z1329,Z1329⟩,⟨Z2230,(R Z6818 u88 88),Z2230,Z2230⟩,⟨(R Z3049 u124 124),(R Z7744 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z541 76),Z5296,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1488 93),Z6286,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3452⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5581 u60 60) u124 124),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1712,(R Z6452 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3771,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z969 84),Z5656,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6498,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z213 1),Z4811,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1172,Z5978,Z1172,Z1172⟩,⟨(R u109 Z2110 109),Z6676,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2871,(R Z7609 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5140 u39 39) u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1363,Z6156,Z1363,Z1363⟩,⟨Z2273,Z6850,Z2273,Z2273⟩,⟨Z3306,(R Z7800 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5451 u60 60) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1508 29),(R (R Z6336 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2484 u80 80),(R Z7145 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1035 84),Z5715,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1831,Z6542,Z1831,Z1831⟩,⟨Z2734,(R (R Z7451 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z275,Z4852,Z275,Z275⟩,⟨Z1210,Z6018,Z1210,Z1210⟩,⟨Z2176,Z6741,Z2176,Z2176⟩,⟨Z2953,(R (R Z7665 u88 88) u104 104),Z2953,Z2953⟩⟩,⟨⟨Z466,(R (R Z5190 u60 60) u124 124),Z466,Z466⟩,⟨Z1409,(R Z6202 u104 104),Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z6869,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3329,(R Z7836 u64 64),Z3329,Z3329⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5492,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z6378,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2522,(R Z7257 u104 104),Z2522,Z2522⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,Z6578,Z1860,Z1860⟩,⟨(R u102 Z2776 102),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z308,(R (R Z4898 u60 60) u124 124),Z308,Z308⟩,⟨(R u93 Z1292 93),(R Z6070 u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,(R (R Z6788 u16 16) u80 80),Z2198,Z2198⟩,⟨(R Z2998 u124 124),(R Z7705 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z502,Z5261,Z502,Z502⟩,⟨(R u84 (R u76 Z1453 76) 84),Z6258,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2339 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3390⟩,⟨⟨(R Z748 u16 16),(R (R Z5539 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1628 u64 64),(R Z6420 u104 104),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2554 113),(R Z7345 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3639⟩⟩,⟨⟨⟨Z174,Z4761,Z174,Z174⟩,⟨(R Z1142 u88 88),(R (R Z5847 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1969 102),(R Z6622 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7522,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),Z5098,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1342,Z6114,Z1342,Z1342⟩,⟨Z2236,(R Z6823 u88 88),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7750,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z545 76),Z5308,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1492 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3460⟩,⟨⟨(R u84 Z920 84),(R (R Z5595 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1736 u33 33),(R Z6460 u88 88),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2600,(R (R Z7407 u16 16) u80 80),Z2600,Z2600⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28540 ok28540)
