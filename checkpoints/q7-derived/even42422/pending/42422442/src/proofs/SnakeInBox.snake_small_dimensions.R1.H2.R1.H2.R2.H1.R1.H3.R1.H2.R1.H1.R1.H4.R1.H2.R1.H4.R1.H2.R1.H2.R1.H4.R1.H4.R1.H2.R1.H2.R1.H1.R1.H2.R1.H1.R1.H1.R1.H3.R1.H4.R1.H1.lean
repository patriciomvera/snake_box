import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s20440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7527055302971760164908) (lf 57349) (lf 57349)) (node (lf 1324114369164197927) (lf 140753998405750) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 12249124504285601153092) (lf 7986913337)) (node (node (lf 1122437) (lf 747682759690207244) (lf 1122437) (lf 1122437)) (node (lf 855780147877691534) (lf 140750776483872) (lf 855780147877691534) (lf 855780147877691534)) (lf 696345) (lf 3359007)) (node (node (lf 117110136348821) (lf 1130512368188047382) (lf 117110136348821) (lf 117110136348821)) (lf 9076653869361651925142) (lf 7852597349) (lf 3514795)) (node (node (lf 101165338640520) (lf 1130511270958104632) (lf 101165338640520) (lf 101165338640520)) (lf 16980091061) (lf 139104127393965) (lf 112161729380396))) (node (node (node (lf 2483134469) (lf 117659824472116) (lf 2483134469) (lf 2483134469)) (node (lf 15637733513) (lf 9076861008551869251592) (lf 15637733513) (lf 15637733513)) (lf 1504262754990112782) (lf 14020088513050675347548)) (node (node (lf 95118293049483) (lf 140747891376140) (lf 95118293049483) (lf 95118293049483)) (node (lf 7717953587) (lf 1108015258624950320) (lf 7717953587) (lf 7717953587)) (lf 2056403) (lf 3522861)) (node (node (lf 87421443301523) (lf 138004547862560) (lf 87421443301523) (lf 87421443301523)) (lf 101717107974297) (lf 16443547813) (lf 3449251)) (node (node (lf 103914386137229) (lf 1044942876092203076) (lf 103914386137229) (lf 103914386137229)) (lf 12819226783) (lf 131957436235950) (lf 116560312827956))) (node (node (node (lf 1105927) (lf 698134917183275016) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 9076870019049658892302) (lf 1417261) (lf 1417261)) (lf 5704818709) (lf 141304157569216)) (node (node (lf 86871016292486) (lf 1062934733740933134) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702322573461) (lf 9076897090125446414440) (lf 134702322573461) (lf 134702322573461)) (lf 16980386013) (lf 3506491)) (node (node (lf 6715326495144419672198) (lf 91269867372582) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1548467) (lf 16577847527) (lf 100065759117336)) (node (node (lf 999903581552459926) (lf 1130534361642156102) (lf 999903581552459926) (lf 999903581552459926)) (lf 55531042086981) (lf 16577896691) (lf 1736788))) (node (node (node (lf 13355835527) (lf 1044920334828765192) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 7305739397988488773654) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7986667543) (lf 3227913)) (node (node (lf 46731190542357) (lf 891797948303196180) (lf 46731190542357) (lf 46731190542357)) (lf 30239992635415) (lf 14967038111) (lf 3342663)) (node (node (lf 18143619751945) (lf 1130538757541249062) (lf 18143619751945) (lf 18143619751945)) (lf 4362575925) (lf 16040943819) (lf 131951865233436)) (node (node (lf 1351717) (lf 1071986464089030764) (lf 1351717) (lf 1351717)) (lf 15637995717) (lf 1135041812513980596) (lf 6641602571436743295004)))) (node (node (node (node (lf 1106053) (lf 9297969755648862617644) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 1153002877594271752) (lf 11745419399) (lf 11745419399)) (lf 15906480325) (lf 958569)) (node (node (lf 80396297311661228071944203) (lf 882790748511567884) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1071961176664227982) (lf 1108015258624950304) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1007711) (lf 3178789)) (node (node (lf 7822230220957885309074) (lf 1071941933532561430) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1515577) (lf 7315693605) (lf 3178857)) (node (node (lf 253979) (lf 1130531062167699512) (lf 253979) (lf 253979)) (lf 1564735) (lf 9298240007368015970476) (lf 138550008840236))) (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (node (lf 101166211170440) (lf 140746883858444) (lf 101166211170440) (lf 101166211170440)) (lf 1974497) (lf 114852565098911132447113276)) (node (node (lf 918820095354028164) (lf 85221680873486) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282388627) (lf 8781695115361749106744) (lf 12282388627) (lf 12282388627)) (lf 9224371956932425629850) (lf 3178801)) (node (node (lf 100615985504407) (lf 747687708499165220) (lf 100615985504407) (lf 100615985504407)) (lf 12953526453) (lf 7986815079) (lf 3391869)) (node (node (lf 990895282651873428) (lf 1071964473856475204) (lf 990895282651873428) (lf 990895282651873428)) (lf 96716463925156082222497824) (lf 62129856913457) (lf 1490998))) (node (node (node (lf 4764803079) (lf 698140414741495816) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416805) (lf 1153003977911222292) (lf 59926672416805) (lf 59926672416805)) (lf 121510330671253) (lf 3162371)) (node (node (lf 783713206178758790) (lf 1107970730014720014) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025301) (lf 1153056760375722092) (lf 134702591025301) (lf 134702591025301)) (lf 14832803997) (lf 3473729)) (node (node (lf 7896026205551489900678) (lf 1130511269750145062) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1564851) (lf 16577781927) (lf 123155503644696)) (node (node (lf 35736342749213) (lf 1130538759688732742) (lf 35736342749213) (lf 35736342749213)) (lf 11953940565911115702276) (lf 16577880243) (lf 1966192))) (node (node (node (lf 7305658333200028598407) (lf 1071941932593037320) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637904994343) (lf 1107975676205760544) (lf 34637904994343) (lf 34637904994343)) (lf 135804116164759) (lf 3457291)) (node (node (lf 86321931657363) (lf 1071941933398343700) (lf 86321931657363) (lf 86321931657363)) (lf 93696104730989123407855638) (lf 17248821469) (lf 3539277)) (node (node (lf 3825410069) (lf 107762541953072) (lf 3825410069) (lf 3825410069)) (lf 4094074925) (lf 1941613) (lf 95668115193886)) (node (node (lf 1315106070263595045) (lf 1108015258624950299) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 1908933) (lf 2023543) (lf 9298077833243826683932)))) (node (node (node (node (lf 1204359) (lf 9298077842039919706156) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 828737101985218568) (lf 100617059360903) (lf 100617059360903)) (lf 8707854107422429315212) (lf 1693418338862825528)) (node (node (lf 13624500363) (lf 1130531059214909452) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446959) (lf 140753998102560) (lf 62126769446959) (lf 62126769446959)) (lf 1810635) (lf 3326245)) (node (node (lf 1237015) (lf 90170355646496) (lf 1237015) (lf 1237015)) (lf 4362543159) (lf 15906709733) (lf 3342697)) (node (node (lf 1302683) (lf 1130534360702631992) (lf 1302683) (lf 1302683)) (lf 4228309039) (lf 7584210991) (lf 116559910174766))) (node (node (node (lf 13221568645) (lf 116561118134336) (lf 13221568645) (lf 13221568645)) (node (lf 127555698213000) (lf 9076861010750892507148) (lf 127555698213000) (lf 127555698213000)) (lf 14430150867) (lf 9445872513900345000124)) (node (node (lf 918828892453707908) (lf 85221681004558) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 29140480991253) (lf 9003074058645175894072) (lf 29140480991253) (lf 29140480991253)) (lf 6241820749) (lf 3391797)) (node (node (lf 118209782161559) (lf 891802896575283236) (lf 118209782161559) (lf 118209782161559)) (lf 864792845495992472) (lf 7449927719) (lf 3506557)) (node (node (lf 18144022421519) (lf 1107993270875504708) (lf 18144022421519) (lf 18144022421519)) (lf 11806208975238511067168) (lf 132507192107241) (lf 131954281152576))) (node (node (node (lf 4764917767) (lf 1130494775062216712) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307651596) (lf 9002758786880050085908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1098999269653364884) (lf 3293443)) (node (node (lf 12013707411) (lf 137998641659924) (lf 12013707411) (lf 12013707411)) (lf 9002857885867424759956) (lf 1826911) (lf 3178821)) (node (node (lf 13745439023113) (lf 1130531060959739942) (lf 13745439023113) (lf 13745439023113)) (lf 1466539) (lf 1621357445551800420) (lf 86871887822876)) (node (node (lf 53330676293663) (lf 1130533264412213352) (lf 53330676293663) (lf 53330676293663)) (lf 117111747289221) (lf 8389566549) (lf 7084360455804573614104))) (node (node (node (lf 145136138895364) (lf 1130538755527983112) (lf 145136138895364) (lf 145136138895364)) (node (lf 25841409253391) (lf 135247849455648) (lf 25841409253391) (lf 25841409253391)) (lf 1108007568553951382) (lf 3490067)) (node (node (lf 86321931657349) (lf 738675561106538518) (lf 86321931657349) (lf 86321931657349)) (lf 101717107859607) (lf 1892581) (lf 3359067)) (node (node (lf 3825410057) (lf 138004279394352) (lf 3825410057) (lf 3825410057)) (lf 8389107757) (lf 62129722466349) (lf 112160789856286)) (node (node (lf 12148121765) (lf 140754334613612) (lf 12148121765) (lf 12148121765)) (lf 630859) (lf 135805928259798) (lf 8264925058224903012382)))) (node (node (node (node (lf 872488965) (lf 7084369478396991160372) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 8781478916191355863048) (lf 11208532105) (lf 11208532105)) (lf 6375923727) (lf 2072827)) (node (node (lf 42334217805837) (lf 1098963530625744908) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369155863667154988) (lf 9076861023945032040484) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 1827019) (lf 3375405)) (node (node (lf 47832446984211) (lf 138001997414432) (lf 47832446984211) (lf 47832446984211)) (lf 3825639449) (lf 16443613413) (lf 3457393)) (node (node (lf 18143888187405) (lf 140749837656120) (lf 18143888187405) (lf 18143888187405)) (lf 12953575599) (lf 131957436268774) (lf 1425454))) (node (node (node (lf 11074183301) (lf 10402881584) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 9002839848374808018958) (lf 11611234443) (lf 11611234443)) (lf 16309182611) (lf 141304224686273)) (node (node (lf 9961448981879698046982) (lf 891797947900542990) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64324987297813) (lf 9076861041537218084932) (lf 64324987297813) (lf 64324987297813)) (lf 6241755165) (lf 3506487)) (node (node (lf 100615985488007) (lf 1071946881670430756) (lf 100615985488007) (lf 100615985488007)) (lf 516139) (lf 16040927463) (lf 86871619387416)) (node (node (lf 86441664369572064459407374) (lf 1130531063107223622) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 140750441922748) (lf 17248952559) (lf 138552156323916))) (node (node (node (lf 11208302727) (lf 882790748243132424) (lf 11208302727) (lf 11208302727)) (node (lf 846771849111306380) (lf 1153055654958497812) (lf 846771849111306380) (lf 846771849111306380)) (lf 1761367) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 85222083657748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 6376054815) (lf 3342661)) (node (node (lf 2214797335) (lf 1130534359494672422) (lf 2214797335) (lf 2214797335)) (lf 2056363) (lf 1974505) (lf 105563585773596)) (node (node (lf 53330676293657) (lf 1130537662458789992) (lf 53330676293657) (lf 53330676293657)) (lf 15503909063) (lf 139104664576213) (lf 105563317338136))) (node (node (node (lf 10268778631) (lf 698139315498287116) (lf 10268778631) (lf 10268778631)) (node (lf 131403384971431) (lf 140749836845088) (lf 131403384971431) (lf 131403384971431)) (lf 712789) (lf 3391773)) (node (node (lf 117108257235077) (lf 1130504671606538262) (lf 117108257235077) (lf 117108257235077)) (lf 105015642742935) (lf 1990887) (lf 3318163)) (node (node (lf 101715094446217) (lf 138005084799024) (lf 101715094446217) (lf 101715094446217)) (lf 12953559197) (lf 139104127639725) (lf 138549069316126)) (node (node (lf 99517413499013) (lf 1108016358472204398) (lf 99517413499013) (lf 99517413499013)) (lf 128656552321162) (lf 135805122822326) (lf 9298077834343338311710))))) (node (node (node (node (node (lf 90119) (lf 7822203208151649861676) (lf 90119) (lf 90119)) (node (lf 1324114368627269638) (lf 5534689829625983565832) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 12249124504285601153036) (lf 974953)) (node (node (lf 1253513) (lf 1130494775330652172) (lf 1253513) (lf 1253513)) (node (lf 1071961176664260774) (lf 1071984262045827104) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 794649) (lf 3473695)) (node (node (lf 117110136283269) (lf 1044920335768289302) (lf 117110136283269) (lf 117110136283269)) (lf 9076626847213796245654) (lf 7047258181) (lf 3539297)) (node (node (lf 101165338624136) (lf 891813891691561016) (lf 101165338624136) (lf 101165338624136)) (lf 12684992669) (lf 9298240007368016167116) (lf 116559775957036))) (node (node (node (lf 4630618117) (lf 131953475846196) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 9003083039456151584776) (lf 12416491657) (lf 12416491657)) (lf 1843405) (lf 14020088513050675347516)) (node (node (lf 112710479093899) (lf 698139315632504846) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282405043) (lf 140753326932016) (lf 12282405043) (lf 12282405043)) (lf 1728667) (lf 3359023)) (node (node (lf 100615582834835) (lf 130852286480416) (lf 100615582834835) (lf 100615582834835)) (lf 12953526455) (lf 15369543845) (lf 3187075)) (node (node (lf 121506572181645) (lf 1130531062973005892) (lf 121506572181645) (lf 121506572181645)) (lf 864796144030826654) (lf 131407344877742) (lf 138550545711156))) (node (node (node (lf 1006706695) (lf 698136016694919176) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 9076897040647423164430) (lf 26941055131685) (lf 26941055131685)) (lf 64327135043605) (lf 141304157438144)) (node (node (lf 95667109314694) (lf 1071941932995690510) (lf 95667109314694) (lf 95667109314694)) (node (lf 103916265447573) (lf 9003083094431732973676) (lf 103916265447573) (lf 103916265447573)) (lf 15101304989) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 137999849750566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548459) (lf 16040911047) (lf 105563317338136)) (node (node (lf 999903581552459918) (lf 1098987171132375110) (lf 999903581552459918) (lf 999903581552459918)) (lf 1459212463857246212) (lf 16443662547) (lf 1753174))) (node (node (node (lf 11208417415) (lf 1130531058946473992) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763625100) (lf 9076626829067826954262) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 47834326425623) (lf 3293449)) (node (node (lf 46732801155093) (lf 1044920335634071572) (lf 46732801155093) (lf 46732801155093)) (lf 34638307581975) (lf 1843297) (lf 3391821)) (node (node (lf 2214797333) (lf 140748629696550) (lf 2214797333) (lf 2214797333)) (lf 4362575917) (lf 16040943787) (lf 138548935098396)) (node (node (lf 29140078338053) (lf 1130534364192292972) (lf 29140078338053) (lf 29140078338053)) (lf 13356277897) (lf 1135041812513849524) (lf 7527046286976412385308)))) (node (node (node (node (lf 1138821) (lf 7527091331768779194412) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 675614713043927048) (lf 15503581351) (lf 15503581351)) (lf 13758931085) (lf 7852597305)) (node (node (lf 9597722763) (lf 891797947766325260) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1099009158747635744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 104576584825608356753915930) (lf 3195173)) (node (node (lf 7822230218758660702340) (lf 1130534358420930582) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35737953558581) (lf 7852564549) (lf 3211625)) (node (node (lf 221203) (lf 1062950677531951160) (lf 221203) (lf 221203)) (lf 4362592311) (lf 9298226494919463764140) (lf 1409068))) (node (node (node (lf 9463472261) (lf 131953610063926) (lf 9463472261) (lf 9463472261)) (node (lf 127555698213028) (lf 6789140486433576091660) (lf 127555698213028) (lf 127555698213028)) (lf 16107962572) (lf 141304224719085)) (node (node (lf 918828891447050372) (lf 738675560569667598) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 9003056044246666379320) (lf 16308953267) (lf 16308953267)) (lf 6510321741) (lf 3211569)) (node (node (lf 118208171548823) (lf 90170355744804) (lf 118208171548823) (lf 118208171548823)) (lf 106115288703129) (lf 7047274567) (lf 3416479)) (node (node (lf 990895282651873420) (lf 1130534361507938372) (lf 990895282651873420) (lf 990895282651873420)) (lf 11806208975238779568176) (lf 62129722695729) (lf 112163071557696))) (node (node (node (lf 1543626759) (lf 85221278220296) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416781) (lf 828743699054985236) (lf 59926672416781) (lf 59926672416781)) (lf 134704470204565) (lf 3187075)) (node (node (lf 1204243) (lf 1130538755930636302) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 9076897093423981297774) (lf 134702322458773) (lf 134702322458773)) (lf 16980353229) (lf 3506497)) (node (node (lf 7896026205551422750854) (lf 891803996086911014) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1564843) (lf 15503777959) (lf 131951596797976)) (node (node (lf 53328528793629) (lf 140750777180230) (lf 53328528793629) (lf 53328528793629)) (lf 14295867589) (lf 16309182643) (lf 2064508))) (node (node (node (lf 1122313) (lf 1098963530357309448) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 140748494503968) (lf 26941189316623) (lf 26941189316623)) (lf 135804116066455) (lf 3195149)) (node (node (lf 99516071190675) (lf 1098963531162615828) (lf 99516071190675) (lf 99516071190675)) (lf 135802102669491) (lf 140752589668572) (lf 3359055)) (node (node (lf 31338296188937) (lf 108862053597232) (lf 31338296188937) (lf 31338296188937)) (lf 4094074909) (lf 68726792478765) (lf 98966650126366)) (node (node (lf 1315106069726666756) (lf 1108015261108060268) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 1613961) (lf 7986667575) (lf 116558702215196)))) (node (node (node (node (lf 1204363) (lf 116559775957036) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 1071931485487104008) (lf 127005875364007) (lf 127005875364007)) (lf 7449698375) (lf 1024123)) (node (node (lf 7453250302387237781643) (lf 1062934733606715404) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446957) (lf 828752495148138532) (lf 62126769446957) (lf 62126769446957)) (lf 2056413) (lf 3162407)) (node (node (lf 30238650343447) (lf 137999849668640) (lf 30238650343447) (lf 30238650343447)) (lf 3825655833) (lf 16443580645) (lf 3195245)) (node (node (lf 1269907) (lf 1098979474550980664) (lf 1269907) (lf 1269907)) (lf 4228309023) (lf 7449927727) (lf 123156980039726))) (node (node (node (lf 10000375941) (lf 138551351017536) (lf 10000375941) (lf 10000375941)) (node (lf 127555698196616) (lf 1107963581577822222) (lf 127555698196616) (lf 127555698196616)) (lf 16309199059) (lf 9445872513899808129212)) (node (node (lf 1171471) (lf 828747553117241358) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 9076861034940148318264) (lf 31339638464533) (lf 31339638464533)) (lf 8389369941) (lf 3424565)) (node (node (lf 100615985488019) (lf 1130512369127571492) (lf 100615985488019) (lf 100615985488019)) (lf 516157) (lf 7986798663) (lf 3539325)) (node (node (lf 86440483642843358226989070) (lf 1130538759554515012) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 11806208974138999439392) (lf 141303419363565) (lf 138551351017536))) (node (node (node (lf 4765048839) (lf 85221278351368) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238057828838834188) (lf 1153022669609173012) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1098995421161226388) (lf 3350935)) (node (node (lf 14161191059) (lf 738675560972320788) (lf 14161191059) (lf 14161191059)) (lf 9002839869819446395028) (lf 794719) (lf 3195205)) (node (node (lf 31337759301653) (lf 1062940781927301158) (lf 31337759301653) (lf 31337759301653)) (lf 1466523) (lf 1908967) (lf 94568469331996)) (node (node (lf 35736342732825) (lf 1071984265065775208) (lf 35736342732825) (lf 35736342732825)) (lf 1026937276964839556) (lf 8389566517) (lf 98966247473176))) (node (node (node (lf 1188963496369373188) (lf 140747891343368) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 34637770711055) (lf 17180262432) (lf 34637770711055) (lf 34637770711055)) (lf 1108003719927611542) (lf 3522835)) (node (node (lf 99516339658901) (lf 747682760361295894) (lf 99516339658901) (lf 99516339658901)) (lf 135802102669479) (lf 1925349) (lf 3473755)) (node (node (lf 84122774184073) (lf 129752774836272) (lf 84122774184073) (lf 84122774184073)) (lf 8389107741) (lf 68726792233005) (lf 116558836432926)) (node (node (lf 11611185285) (lf 1099009161364930670) (lf 11611185285) (lf 11611185285)) (lf 614411) (lf 135805928259766) (lf 95668115193886)))) (node (node (node (node (lf 1409359877) (lf 7822284277342989189172) (lf 1409359877) (lf 1409359877)) (node (lf 15637733541) (lf 1153022668803866632) (lf 15637733541) (lf 15637733541)) (lf 7449665551) (lf 2056435)) (node (node (lf 9887652997285959254020) (lf 1130537656284774412) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 8560181054193896308774) (lf 1466419) (lf 1466419)) (lf 2056415) (lf 3391789)) (node (node (lf 47830836371463) (lf 127553751547936) (lf 47830836371463) (lf 47830836371463)) (lf 4362543129) (lf 15906676933) (lf 3482023)) (node (node (lf 33537319477261) (lf 140754334187576) (lf 33537319477261) (lf 33537319477261)) (lf 12953575583) (lf 1080995317913796782) (lf 100067638165556))) (node (node (node (lf 13221666949) (lf 107762542403652) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 9076626824669780443150) (lf 15772000427) (lf 15772000427)) (lf 1089988771796639890) (lf 141304224555201)) (node (node (lf 96217938911371) (lf 1130512367651176462) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 8781713137456840015942) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8389369885) (lf 3359035)) (node (node (lf 118208171532423) (lf 1098968479434702884) (lf 118208171532423) (lf 118208171532423)) (lf 417835) (lf 16577798375) (lf 94568200896536)) (node (node (lf 105014031999119) (lf 1062958374113345606) (lf 105014031999119) (lf 105014031999119)) (lf 140750441922744) (lf 16175177961) (lf 1671244))) (node (node (node (lf 13355786375) (lf 1130511267736879112) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763674276) (lf 828744798566613014) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 5839151175) (lf 3547567)) (node (node (lf 1220629) (lf 828747553519894548) (lf 1220629) (lf 1220629)) (lf 31339772796967) (lf 778271) (lf 3162439)) (node (node (lf 31337759301641) (lf 1098969578946330662) (lf 31337759301641) (lf 31337759301641)) (lf 2056347) (lf 7449976939) (lf 112160655638556)) (node (node (lf 10625612834976808796184) (lf 1108013062084804712) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 14430036103) (lf 139104664461525) (lf 116558433779736))) (node (node (node (lf 10268778631) (lf 698140415009931276) (lf 10268778631) (lf 10268778631)) (node (lf 105015105872015) (lf 1107993268392067104) (lf 105015105872015) (lf 105015105872015)) (lf 794711) (lf 3473693)) (node (node (lf 117110136316053) (lf 882790749182656534) (lf 117110136316053) (lf 117110136316053)) (lf 135801968320663) (lf 1990891) (lf 3375457)) (node (node (lf 828746454143238280) (lf 135250333057072) (lf 828746454143238280) (lf 828746454143238280)) (lf 16980123837) (lf 132507057823917) (lf 1294366)) (node (node (lf 1026919682631049348) (lf 1130538762373087342) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1679437) (lf 1112522164304265398) (lf 112160789856286))))) (node (node (node (node (node (lf 155659) (lf 7527082324569524437036) (lf 155659) (lf 155659)) (node (lf 1324114369164140550) (lf 666607513789169672) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 13758980237) (lf 7986815033)) (node (node (lf 1138699) (lf 85221546786828) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 1108013059601661984) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 761931) (lf 3490079)) (node (node (lf 6641530511650192507012) (lf 1130531059885998102) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9076653869361651826838) (lf 7047258149) (lf 3162467)) (node (node (lf 1269787) (lf 1130512370469748792) (lf 1269787) (lf 1269787)) (lf 16980091053) (lf 9298240007368016167084) (lf 123156845821996))) (node (node (node (lf 2483200005) (lf 138550545711156) (lf 2483200005) (lf 2483200005)) (node (lf 15637880997) (lf 9076870015751124008968) (lf 15637880997) (lf 15637880997)) (lf 1974477) (lf 14020088513050675216444)) (node (node (lf 95118293049477) (lf 698140415144149006) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 9076689898154307928120) (lf 12148170899) (lf 12148170899)) (lf 2056395) (lf 3457327)) (node (node (lf 118207768879251) (lf 135247849324571) (lf 118207768879251) (lf 118207768879251)) (lf 106115288719513) (lf 1892455) (lf 3219847)) (node (node (lf 846763051944411276) (lf 1062957274601717828) (lf 846763051944411276) (lf 846763051944411276)) (lf 1581121) (lf 1974385) (lf 1474612))) (node (node (node (lf 1543577607) (lf 698139315229851656) (lf 1543577607) (lf 1543577607)) (node (lf 33538393350181) (lf 675621310113693716) (lf 33538393350181) (lf 33538393350181)) (lf 117112149942421) (lf 141303352131776)) (node (node (lf 95668115988618) (lf 1130534357884059662) (lf 95668115988618) (lf 95668115988618)) (node (lf 101716973625493) (lf 9076870070726705397868) (lf 101716973625493) (lf 101716973625493)) (lf 14832804045) (lf 3375425)) (node (node (lf 7896026205551489900690) (lf 1130504672680280102) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1548443) (lf 16040911015) (lf 116558433779736)) (node (node (lf 8191210140077751713934) (lf 1130537660177088582) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1459221259950268420) (lf 16443662515) (lf 1835104))) (node (node (node (lf 13355901063) (lf 1062934733338279944) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 1153022669743390742) (lf 1433647) (lf 1433647)) (lf 65426780905495) (lf 3326217)) (node (node (lf 46732801187861) (lf 1130531059751780372) (lf 46732801187861) (lf 46732801187861)) (lf 65424633159703) (lf 1585320401457348640) (lf 3457357)) (node (node (lf 31337759285257) (lf 101165472088112) (lf 31337759285257) (lf 31337759285257)) (lf 4362575901) (lf 15772246187) (lf 1277980)) (node (node (lf 55528894341157) (lf 1099008061853302892) (lf 55528894341157) (lf 55528894341157)) (lf 1908935) (lf 1103514964915290292) (lf 7822284264148849655836)))) (node (node (node (node (lf 1204357) (lf 100067101294636) (lf 1204357) (lf 1204357)) (node (lf 12282290311) (lf 6789077433839769534472) (lf 12282290311) (lf 12282290311)) (lf 15906480269) (lf 958521)) (node (node (lf 13624254603) (lf 1130512367516958732) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622125) (lf 1108016358136594464) (lf 35737416622125) (lf 35737416622125)) (lf 1827037) (lf 3227941)) (node (node (lf 7822230220957683957892) (lf 1098963531296833558) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3825655861) (lf 7852564517) (lf 3228009)) (node (node (lf 221195) (lf 1130533261190987832) (lf 221195) (lf 221195)) (lf 4362592303) (lf 9298240007367613317292) (lf 100067235512366))) (node (node (node (lf 10000343173) (lf 112163071557696) (lf 10000343173) (lf 10000343173)) (node (lf 127554490237064) (lf 828739301008605196) (lf 127554490237064) (lf 127554490237064)) (lf 5839167571) (lf 141304224719037)) (node (node (lf 918828892453707914) (lf 747682759824424974) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1089971177462849682) (lf 9076843020541638803512) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 8389402717) (lf 3244337)) (node (node (lf 100615582834823) (lf 828752501791981604) (lf 100615582834823) (lf 100615582834823)) (lf 12416622745) (lf 7047274535) (lf 3441021)) (node (node (lf 8117414155484147122316) (lf 1098986071620747332) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11806208975238779568160) (lf 1657386792662171696) (lf 116561118134336))) (node (node (node (lf 2617368583) (lf 738675560167014408) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 1107966880112705556) (lf 59926403915789) (lf 59926403915789)) (lf 1098999269653364932) (lf 3195139)) (node (node (lf 82814444134824463330082835) (lf 140747891392526) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 6936804533563976614036) (lf 1153056760912593012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14832738461) (lf 3522881)) (node (node (lf 1253401) (lf 1130512369261789222) (lf 1253401) (lf 1253401)) (lf 1564827) (lf 9076870068535266164902) (lf 138548666662936)) (node (node (lf 35736342749209) (lf 140754334302278) (lf 35736342749209) (lf 35736342749209)) (lf 14295801989) (lf 9224480056519836713138) (lf 7084252369413516525592))) (node (node (node (lf 1188963496369373188) (lf 1130537656016338952) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026184060967) (lf 1107976775717404704) (lf 61026184060967) (lf 61026184060967)) (lf 1108007568553951430) (lf 3244301)) (node (node (lf 117108257235091) (lf 1130537656821645332) (lf 117108257235091) (lf 117108257235091)) (lf 105015777091751) (lf 843877) (lf 3457359)) (node (node (lf 2214797321) (lf 138001997414448) (lf 2214797321) (lf 2214797321)) (lf 8389107765) (lf 68727060930637) (lf 100066161770526)) (node (node (lf 1315106070263537668) (lf 1108015258960576620) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 1908873) (lf 135805995245751) (lf 138548935098396)))) (node (node (node (node (lf 80273610948740) (lf 105564793733166) (lf 80273610948740) (lf 80273610948740)) (node (lf 1035927981531652230) (lf 1107960283042938888) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 5033746447) (lf 1007731)) (node (node (lf 1155085) (lf 1071941932861472780) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430828) (lf 8707691955289546227748) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1810587) (lf 3211559)) (node (node (lf 47830836387863) (lf 10402267168) (lf 47830836387863) (lf 47830836387863)) (lf 35737953542169) (lf 15638241477) (lf 3244397)) (node (node (lf 1269899) (lf 1130537659237564472) (lf 1269899) (lf 1269899)) (lf 4228243487) (lf 132507192090799) (lf 131953073193006))) (node (node (node (lf 11074117765) (lf 116561923440716) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 140747018076174) (lf 3154485291) (lf 3154485291)) (lf 16309215443) (lf 9335178535360133824700)) (node (node (lf 3154239499) (lf 882790748645785614) (lf 3154239499) (lf 3154239499)) (node (lf 64325255864357) (lf 9076870042139403075640) (lf 64325255864357) (lf 64325255864357)) (lf 6241820701) (lf 3359031)) (node (node (lf 118208171532435) (lf 1044925283906158628) (lf 118208171532435) (lf 118208171532435)) (lf 499755) (lf 7986798631) (lf 3383707)) (node (node (lf 86441664369572614550798358) (lf 140750642962500) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115624304824) (lf 16175194349) (lf 1572928))) (node (node (node (lf 9597689991) (lf 828747552714588168) (lf 9597689991) (lf 9597689991)) (node (lf 103915460010125) (lf 9002902902068126203924) (lf 103915460010125) (lf 103915460010125)) (lf 9003002017000365523092) (lf 3449251)) (node (node (lf 12013723795) (lf 747682760227078164) (lf 12013723795) (lf 12013723795)) (lf 9002857884217955877012) (lf 6510338079) (lf 3227973)) (node (node (lf 1677910037) (lf 1130533259983028262) (lf 1677910037) (lf 1677910037)) (lf 2056371) (lf 16175145189) (lf 95667980976156)) (node (node (lf 53328528777241) (lf 1130534363923857512) (lf 53328528777241) (lf 53328528777241)) (lf 1630279) (lf 7852433461) (lf 7084369463003828371480))) (node (node (node (lf 145137145552902) (lf 140754333794312) (lf 145137145552902) (lf 145137145552902)) (node (lf 61026049777679) (lf 1071957873766367264) (lf 61026049777679) (lf 61026049777679)) (lf 1108007568553853078) (lf 3195157)) (node (node (lf 117108525703317) (lf 1130494776001740822) (lf 117108525703317) (lf 117108525703317)) (lf 135802102669463) (lf 1990885) (lf 3490139)) (node (node (lf 101715094462613) (lf 130852286480432) (lf 101715094462613) (lf 101715094462613)) (lf 12953559221) (lf 110016382146554406048989228) (lf 117658348077086)) (node (node (lf 15369347237) (lf 1130537662861443182) (lf 15369347237) (lf 15369347237)) (lf 13758980235) (lf 135805928128694) (lf 100066161770526)))) (node (node (node (node (lf 2483101701) (lf 9298023803242437673012) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 8781695088973470040072) (lf 12416508041) (lf 12416508041)) (lf 1504262754990112838) (lf 2056427)) (node (node (lf 9887797112474035109892) (lf 1107970729880502284) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3691421747) (lf 9076861025044543668262) (lf 3691421747) (lf 3691421747)) (lf 1826971) (lf 3440941)) (node (node (lf 47832447049751) (lf 138004279394336) (lf 47832447049751) (lf 47832447049751)) (lf 106115288719541) (lf 15906676901) (lf 3252619)) (node (node (lf 85837127663781805736280084) (lf 891820488761327684) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819292335) (lf 1080995317913796782) (lf 105565196386356))) (node (node (node (lf 13221798021) (lf 129752774959212) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 9076861011850404134926) (lf 11745452171) (lf 11745452171)) (lf 1744981) (lf 141303419248833)) (node (node (lf 96217938911367) (lf 1044920335231418382) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 9076861042636729712710) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15101305045) (lf 3391803)) (node (node (lf 118209782210711) (lf 1107975678689460260) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558540946620442) (lf 15638257863) (lf 95667712540696)) (node (node (lf 855771350710796430) (lf 1130533262130511942) (lf 855771350710796430) (lf 855771350710796430)) (lf 140750441906360) (lf 17248952557) (lf 123159530176596))) (node (node (node (lf 10134610055) (lf 891797947497889800) (lf 10134610055) (lf 10134610055)) (node (lf 1062944631225090188) (lf 1107967979624333334) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 7986667591) (lf 3178761)) (node (node (lf 15944596496403) (lf 882790749048438804) (lf 15944596496403) (lf 15944596496403)) (lf 31339772698647) (lf 15101321431) (lf 3211591)) (node (node (lf 1677910025) (lf 1130537658029604902) (lf 1677910025) (lf 1677910025)) (lf 9224227824150015983770) (lf 16040960235) (lf 116558702215196)) (node (node (lf 10625756950164884652056) (lf 1130538761970434152) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 126458200121478) (lf 139104664330421) (lf 7822131141761518780444))) (node (node (node (lf 1122439) (lf 85221546655756) (lf 1122439) (lf 1122439)) (node (lf 131404458746023) (lf 140750642249760) (lf 131404458746023) (lf 131404458746023)) (lf 712729) (lf 3490077)) (node (node (lf 99516339626117) (lf 1130511268676403222) (lf 99516339626117) (lf 99516339626117)) (lf 7010591510958326464662) (lf 133056612319460) (lf 3408225)) (node (node (lf 84122707067016) (lf 17181138992) (lf 84122707067016) (lf 84122707067016)) (lf 12685058221) (lf 139104396091565) (lf 95669054717996)) (node (node (lf 1368103) (lf 140753461534830) (lf 1368103) (lf 1368103)) (lf 42336231399437) (lf 7986913385) (lf 116558836432926))))) (node (node (node (node (node (lf 1161938600137375748) (lf 8855247897879028072492) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12282355879) (lf 6789068426640514777096) (lf 12282355879) (lf 12282355879)) (lf 14832738501) (lf 974905)) (node (node (lf 1006739467) (lf 828747552983023628) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 140753058463776) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 778315) (lf 3244321)) (node (node (lf 7822122132367603810436) (lf 1062934734277804054) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9076653868811560468630) (lf 7315693637) (lf 3309923)) (node (node (lf 237595) (lf 1044936279022436408) (lf 237595) (lf 237595)) (lf 16980091037) (lf 8855504637150434525356) (lf 131952938975276))) (node (node (node (lf 4630683653) (lf 105565330604086) (lf 4630683653) (lf 4630683653)) (node (lf 15637717129) (lf 1107962482066194444) (lf 15637717129) (lf 15637717129)) (lf 16175079629) (lf 14020088513050138345532)) (node (node (lf 112711552966797) (lf 1130485979371716622) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308936883) (lf 8707908139066776682552) (lf 16308936883) (lf 16308936883)) (lf 1663131) (lf 3506479)) (node (node (lf 87421443301511) (lf 135248185573408) (lf 87421443301511) (lf 87421443301511)) (lf 12416639129) (lf 7449944167) (lf 3375485)) (node (node (lf 990878240020267148) (lf 1130533261996294212) (lf 990878240020267148) (lf 990878240020267148)) (lf 35737953509409) (lf 62129856946225) (lf 138550679928886))) (node (node (node (lf 2617319431) (lf 1130484879457419272) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 6789077440436839301140) (lf 26941055082509) (lf 26941055082509)) (lf 134704470319253) (lf 1157563658807279808)) (node (node (lf 95668115988614) (lf 1098963530759962638) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702591025317) (lf 9076897092324469669996) (lf 134702591025317) (lf 134702591025317)) (lf 16980353237) (lf 3408193)) (node (node (lf 7896026202252887867526) (lf 882796796832153638) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 2056381) (lf 16577781959) (lf 117657945423896)) (node (node (lf 18144022470681) (lf 1107994370387132486) (lf 18144022470681) (lf 18144022470681)) (lf 1459221260487139332) (lf 16577880275) (lf 138554572243056))) (node (node (node (lf 13356032135) (lf 1130533257969762312) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349415) (lf 9076861016248450646038) (lf 26941189349415) (lf 26941189349415)) (lf 118211661586583) (lf 3391755)) (node (node (lf 83418980732527781374738436) (lf 1062934734143586324) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 93694038668630720082395158) (lf 17248821471) (lf 3490125)) (node (node (lf 1677893641) (lf 138001057775664) (lf 1677893641) (lf 1677893641)) (lf 8389140541) (lf 9224444023324234301610) (lf 94568603549726)) (node (node (lf 1315079681447600132) (lf 1130537662727225452) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 1630345) (lf 1135041811574325428) (lf 105563585773596)))) (node (node (node (node (lf 1138823) (lf 7822338316140471222316) (lf 1138823) (lf 1138823)) (node (lf 15503515783) (lf 1153003977105915912) (lf 15503515783) (lf 15503515783)) (lf 130305886822541) (lf 860217)) (node (node (lf 13624270987) (lf 1044920335097200652) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 1108019656671526944) (lf 62125695688749) (lf 62125695688749)) (lf 1810643) (lf 3309861)) (node (node (lf 7822230220957885309060) (lf 1130538756467507222) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737953558553) (lf 6778560549) (lf 3309929)) (node (node (lf 1286299) (lf 1071957876786708536) (lf 1286299) (lf 1286299)) (lf 4362592287) (lf 1957999) (lf 105564793733166))) (node (node (node (lf 11074084997) (lf 9298113881832055013440) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279761125512) (lf 8707691942095406694412) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 5704933395) (lf 141304224653533)) (node (node (lf 7527046286980775231620) (lf 1130494775464869902) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 8781713129760258621496) (lf 1482805) (lf 1482805)) (lf 6510321693) (lf 3309873)) (node (node (lf 118207768879239) (lf 882795697320525860) (lf 118207768879239) (lf 118207768879239)) (lf 12953526425) (lf 7449927751) (lf 3473789)) (node (node (lf 1302559) (lf 1130537660042870852) (lf 1302559) (lf 1302559)) (lf 11806208975238779502624) (lf 1657386792527921200) (lf 123158187999296))) (node (node (node (lf 2617434119) (lf 747682759421771784) (lf 2617434119) (lf 2617434119)) (node (lf 90671650296583557193433100) (lf 140747420729364) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 990909030104334484) (lf 3219847)) (node (node (lf 10134659219) (lf 698140415546802196) (lf 10134659219) (lf 10134659219)) (lf 9002857885867424759972) (lf 16980353181) (lf 3547567)) (node (node (lf 18143619768341) (lf 1044926383417786406) (lf 18143619768341) (lf 18143619768341)) (lf 2056383) (lf 1908841) (lf 1245208)) (node (node (lf 53328528793625) (lf 1062977065811017832) (lf 53328528793625) (lf 53328528793625)) (lf 15369543813) (lf 2007157) (lf 6715425574329711493144))) (node (node (node (lf 1188963496369373188) (lf 1107970729612066824) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026184060943) (lf 140748628738080) (lf 61026184060943) (lf 61026184060943)) (lf 999917328870719638) (lf 3162383)) (node (node (lf 117108525670547) (lf 1130538756333289492) (lf 117108525670547) (lf 117108525670547)) (lf 135802505339063) (lf 1594336947366314084) (lf 3490127)) (node (node (lf 3825475609) (lf 127553751547952) (lf 3825475609) (lf 3825475609)) (lf 4094009373) (lf 68727060930605) (lf 105563719991326)) (node (node (lf 10773348927599370608644) (lf 1130538762238869612) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 127556637982856) (lf 135805189939383) (lf 94568603549726)))) (node (node (node (node (lf 1089541) (lf 116559910174766) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 140746615422984) (lf 12416508069) (lf 12416508069)) (lf 7449862215) (lf 1007723)) (node (node (lf 42333143932939) (lf 1130534357749841932) (lf 42333143932939) (lf 42333143932939)) (node (lf 1369155862660497452) (lf 8781713118765142343716) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 1827027) (lf 3309863)) (node (node (lf 47832447000599) (lf 101165472088096) (lf 47832447000599) (lf 47832447000599)) (lf 4362543157) (lf 15638241445) (lf 3375473)) (node (node (lf 1286173) (lf 1130538758749208632) (lf 1286173) (lf 1286173)) (lf 12953575607) (lf 132507192058031) (lf 138550143057966))) (node (node (node (lf 13221601413) (lf 131955623329876) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 8781478919489890746382) (lf 11745468587) (lf 11745468587)) (lf 14430134419) (lf 141304224686305)) (node (node (lf 3154370575) (lf 1130511268139532302) (lf 3154370575) (lf 3154370575)) (node (lf 64325255864341) (lf 9076897063737167347768) (lf 64325255864341) (lf 64325255864341)) (lf 8389369933) (lf 3408183)) (node (node (lf 118209782145171) (lf 1062939682415673380) (lf 118209782145171) (lf 118209782145171)) (lf 516147) (lf 6912794663) (lf 85772107743256)) (node (node (lf 86441664369572614550798350) (lf 1044943975603830854) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1153027620231151800) (lf 16175194345) (lf 131955086458956))) (node (node (node (lf 10134560903) (lf 1130504670667014152) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 9076861015148939018260) (lf 130303739076749) (lf 130303739076749)) (lf 1098999269653250196) (lf 3482023)) (node (node (lf 14161207443) (lf 1130494775867523092) (lf 14161207443) (lf 14161207443)) (lf 9002857885867424645268) (lf 778327) (lf 3293509)) (node (node (lf 18143619768329) (lf 1071947981182058534) (lf 18143619768329) (lf 18143619768329)) (lf 1400987) (lf 1908965) (lf 98966515908636)) (node (node (lf 53330676293661) (lf 1099005862830047336) (lf 53330676293661) (lf 53330676293661)) (lf 1468229559387742214) (lf 68727329169461) (lf 7822284261949826400280))) (node (node (node (lf 145137145552900) (lf 698136016963354636) (lf 145137145552900) (lf 145137145552900)) (node (lf 91277957943850287122169870) (lf 1107986671322202144) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 9076798001593970114710) (lf 3162391)) (node (node (lf 99516071190661) (lf 85222217875478) (lf 99516071190661) (lf 99516071190661)) (lf 100617327796375) (lf 1925351) (lf 3539291)) (node (node (lf 101715094462601) (lf 134150821412912) (lf 101715094462601) (lf 101715094462601)) (lf 12953559213) (lf 132507057873069) (lf 123155906297886)) (node (node (lf 12148056197) (lf 1108016360619688046) (lf 12148056197) (lf 12148056197)) (lf 15772246155) (lf 1112522164304265398) (lf 105563719991326)))) (node (node (node (node (lf 4630585349) (lf 105565196386356) (lf 4630585349) (lf 4630585349)) (node (lf 15637880999) (lf 8781713103371979554824) (lf 15637880999) (lf 15637880999)) (lf 1504253957554880526) (lf 2072701)) (node (node (lf 9887797121270128132100) (lf 1130538755796418572) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3557187603) (lf 1062950674377408560) (lf 3557187603) (lf 3557187603)) (lf 1728715) (lf 3457325)) (node (node (lf 84023517438318590189256710) (lf 129752774836256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12416639157) (lf 16443547845) (lf 3424633)) (node (node (lf 85837127663781805736280076) (lf 1130512371275055172) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12819292319) (lf 131957436268718) (lf 112162266251316))) (node (node (node (lf 7231862348606289805445) (lf 130852286586990) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15771984011) (lf 9003083042754686468110) (lf 15771984011) (lf 15771984011)) (lf 7852433477) (lf 141304157569248)) (node (node (lf 783713206178758790) (lf 1130531059349127182) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740181) (lf 9076861061328427384936) (lf 101716973740181) (lf 101716973740181)) (lf 15101305037) (lf 3473723)) (node (node (lf 118209782145159) (lf 140748495478820) (lf 118209782145159) (lf 118209782145159)) (lf 1564861) (lf 15638257831) (lf 98966247473176)) (node (node (lf 999886538786652302) (lf 1071965573368102982) (lf 999886538786652302) (lf 999886538786652302)) (lf 1613893) (lf 1990771) (lf 138552693194836))) (node (node (node (lf 11208351879) (lf 1130512367248523272) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674252) (lf 140747554947094) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 5839052823) (lf 3211529)) (node (node (lf 29139004497941) (lf 1130511268542185492) (lf 29139004497941) (lf 29139004497941)) (lf 65424767508519) (lf 15101321375) (lf 3293511)) (node (node (lf 3825410071) (lf 1107976778201088038) (lf 3825410071) (lf 3825410071)) (lf 1548349) (lf 15906726091) (lf 123155772080156)) (node (node (lf 10625756967207516225560) (lf 140753058881640) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 1630405) (lf 1135041812513980628) (lf 86871887822876))) (node (node (node (lf 10268778629) (lf 738675560435449868) (lf 10268778629) (lf 10268778629)) (node (lf 131403384938639) (lf 1107994367903711264) (lf 131403384938639) (lf 131403384938639)) (lf 794709) (lf 3522845)) (node (node (lf 117108525670533) (lf 891797948437413910) (lf 117108525670533) (lf 117108525670533)) (lf 9076653869361651925158) (lf 7315726437) (lf 3490145)) (node (node (lf 828746454143238280) (lf 882806692436803640) (lf 828746454143238280) (lf 828746454143238280)) (lf 12685058205) (lf 139104127590573) (lf 105564659515436)) (node (node (lf 1324087980348203014) (lf 140753864188020) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 59928551661581) (lf 974965) (lf 138549069316126))))))
set_option maxRecDepth 524288 in
private def p20440 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2efe06984a8889311245df4c238a822ef2610c06305f62eba5c0c5191701307e00d816700e5307622f83d6983714b45f24c19811a12a260bc06107b9305628185270b5215425f9c5c10a3e2fca609c5490be130462af84a8981f1c3c331c6f90cc601c2606c55d0c56160a388c6650e22154236dc6db0e4619740004c0b8b561542604c4c508a11c4e39287128cdf1c8c33745758496141c1ff8574980f19dc14b4c0580260322601c24b07fe027a35dc7350d760cf22b1c5630b393006288855d0b62161a5ffc2dd17cd115e2e085f288a7114c24784568d53014c5ff46938992069a24cc49f093211b233bc6a90d250b0e3918676857f0b0c15f835c97ff14cc5ec80768aeb156c2ba4bfd859204225fdc26501850b96172846517ce2f665ec86de97f301242994bf78c5619025fac5b117792fce22582c90bc92e7600980ae80ef14d45ce40758aba161a000c075000201da5f8c01f078d2d7e0ba8b5e97df16c429c859c97db16c45a54bd197a2160a5c0c5c10c56177a369cb810da506860d0810c97d7007c23a4be98b8217c25f3c5370409199e3338088971f056c16e8b8f00e92f96135820297c714dc10283d705b211642fb4be184ca03225efc033016114ce299845d07ad2f7659b86dc97b70b240854bd98df21a5a5ebc5410bf613ec2d14bd584da080a5e9c58517a313ec2ef44758a1610fc1e3447388e6125c23a4bcf886211c25e6c5c10a3e13f25e5c441078d2f2617282d688cb14cc23283d6860b1be4331430386060d24182404b809606c408f4bc7801a00240a042d78a5a013c10242d385ae0d0416945e782561384238414981ea13242284145829200440a245e3819e04122c6c5e709ea178a2c4c58d09e616225e2c72f0d3f1c6c34f482f8ba617544174af78e662bdc350c6cf0d412f0e11a82769783148c0fd4bbf888a12a25dec55d0b350bbe2e085e085d70bbc175835c97770e7417e47118d861c425dcc021049a07aa5dbc0cf02152ed604580aa9767033c5d8c08b002917e62e085e48beb17d427c85f8975303bc5d44baf8a9208525d6c34b04b52eae27a843907a613240778450975313241d84ba78a462d7407783d2974b17cc2f882fb08dd06ae0c781aa9747022c0544ba1832a063c05440c1811603025cfc23900292e7616f820497370e641da4b9984ca167255bc6090c1e2ada5cbc5430b312e5602983d697270a8c1ae4b918a8a13f254dc04700922a6a5c7c205171b167c32e4b8b8cba01c25c4c22304b12e1e13280c6970b2e143d185d10f412e162e985d50f7d2e0e038868b8d162e06392865e8d5b1c743564b7f8aa2080c2cf87088d531c8c3544b7d80e22dee36d87230cb92de6008801301812dde27e861b0b8e12a20f7cb2f03dd1c7e1c683aa8cab195438f4b758e461b6a311c6130c452dce0b0815702d6291a5b8c2810b391886309862096df08242ce4b6d8c36170c2544b6b8566141401281ec8163033c08340ad815a002c05845a1873e16825b4c1890726044c0da46ff83120e5405b81b68c9f176c2ec84fc8c670dc42b986268c6313941d784cb8dfe1c0436541c1832207021dec4cb0c65043e30c86310c66170428c84fc82130424006810e87770ef419f83ba8c9b001c327864c96cf023420280aa96cb0194235854707b92d8e28281ea96c30aac1ae4b5f819e051a5aec03d002919d6392867496b7231446184a88daf1be436b4b598e4a1a2a5abc5c10bed2d56068835c8d2300e4165810a8ca7194c3484093832a024a5a9c08f01812d462a1854b05052d3e0f98014969b004c0a04b4b8aba166206ac0d502812d2606781408cfb130c33e4b47870606a25a2c0ff01de0052076c0ed01f200525a1c4fb0bc106a626481a8968313142274b3f8a960f7259ec54b04292cee36a866d8e3a19b2598c18f16611bae39a86ea8e2b1c7438a4b398c3218ca59bc7250da52cd600085070aea2cce1e287150e3a1b52376c6790df9195e32b86ec8d371cac34d4b29831e2ca2598c37903552cbe36b86f90d1d2b5e2668ad6965b04ac0c04b29899e2ca2595c191032a0302594c38703552c9e2e9836d0c492c9611b8282964713c42f94b2189f213ec2cc4b1f89e213cc2cc4b1d8cb21cc258dc5410be51c6632b871896331ca45834b1786ee0ed2583c36b160d2c561bb8b13865e0ed2588c32b15b52c3e1a8828a961b08dc12f4b0b87ea12a2366c6130d992c2602e80c0960f184c25d85d30c492b9e1c58ae6960b2bb41d64b038d8e19e6395867896032bb41d54aff83e20df412c4afd8d8e1ac639586b095f70a7415e4af987a2005257bc56f04a12bd61518af3846e0df41ae4af1830e12ec0ce4aef8c260c5c2e983ab0c462bb639486c695d70dfc07983b095d306ac0d3837f02152b9e14e82e88e0b0c9c0c046cd897618922d0c191025207022cfc7230d25031e2cf84f70b410316062800f018d196e32d86cc8c97192c38284ee8d4b1c6c35246a38e6a1a8a572c0cf0029070e0c881c295c710c422847298e561ca2570c6c50d031cd434046858e021a1256fc34105fd2b761948adb86ea0ed256cc33904a12b5e0c780a70cfb0e0c0d546598cb219f21d9c4d309c906a60c780f503510ec60c781a886670ecc19983b095ab061c257836503ae0672569c08303052b46187838b07612b3e2b383570951) (ReplayFast.packedGroup 6 0x321608f85b91591320e295801d1903141459f4c75803e01ca636c0c7023d2b1627d84f30bc9047e5628c6d157e047c5188c7515322a8463fc5050a4e16a46228c4c98fb006463dc04300e131e606782c5021531d6209865d0b3e2b141318a2118ea2a740238bd5154131d66368c73957e31663078c768827098c510841300012cfe3888070823f2b146368abf0a4e098c510811f153214142098aa10b52154437bc70f060a000220bc3fb0789104e1318c591441047e37b82631442047c51e804300e2104c55e8ac518da2afc29383050e1e2a842d48acf18e5047e63a8a57006a1bdc2098abd18da2afc1318a210116018400a80cb018206bc3a38b3f00e619742cf82c3082e116409a811f14cd2cfe1318a21008a011c5338a9d026a2cfa63ac263144200d42098abd18ea28f4030808b002a033c53380450dee01c432e82c30b3e032c6368abf0182030c20b81af04ca116408f8ae702b62a7463bc2171565105e03080c307ba09942a5841698eb00d437b8aa104c628840218ac518da2afc29385a904de01c433083050d5a1c3c14b8acf0aa2090455c850117820b2c5634c7387be2ae2638c17100011bde00b8c7088272b146368abf0a4e104c01b80331572295c37b8ba698d3054403946f798da2afc63a8ac4882f2b9c54e4413958a104c20d8a3c88272b146368abf0a4e098c510808b18e6104c00e801f00362a6455c8a5708162e8c37b805d18d1104e5628263144201246368abf0a4e2a24639841708260f5c04a89e913da31dc52b816100e6197c59b8b5918f22ae42058ba3176a09041c18b6307622a64264852307a531de639808b18ed31e62818c6a98ef2b146368abf0a4e30745338ae580ba2b9263ac5a9154131ce1318a2100921b84332807118e331b455f82631442007400f801b15322ae452b852308160f4c174c44b05d131b66368c6f87d22ae2636cac507ca2af429782631442012455089e913da007c0388413082e197c32e8b3716b2167c5ba8bd507ae2a7410d8a990a1e3134635c3c7078a12c421684030dc61afa634cc1d14cd319e10d8a9897ab14c45ea4c6584c6288400e82251531318e29886f098bb0ad462e4c6184c601c45104c5f8a1e0f1262ac5310032315262ec50d03d90c06151830098b70f9455e4c5982da2a2262bc16b1511315613a8c5380e22e341014c5180aa313e0458bfa989b008412381ea9897009c15981ec9893013c16e8204988f03ec5714c4596b21c2c2a846538052143c5e582b30db2194c0f6474782c62a22131c74707ce2af4622826307da2afa131ca99188e098c3344c479542005c018802d00562ae452b8a31088230b61238b2e84c705dc2958aa1043a2a740298609158e30b4623843d0882098c52b4c478052141459783c70da22cdc2cf870b04060a3c2a84c4587da2afc30782231565310e0258a88985b0fac55c4b2f8a1e07ac59783c68e8f020c53383e7157a11cc22f874702b22a2239dc28d0e751ade1bb83b50696097a266c0f306fe13341d846698c1e2aca1c8c029078e07b421e8c2c85d3182456342b18cbe19745ac859f03da07ac101820506d20ac411a83910cd21adc1744c41808e307a0a3c59f17f62f9c00981469837009c60d4bfb8a6e014c2cf8bfb040530fe13f8545042930760288c1c987b0c941da4c3b85460b3261ccb37078930de22583d2986b13dc2c14b3b8a0e021c011824b013e2cec1e24c1b88820f0a605c54307b92ffe25e844e979b15745e6414785b2051a5f1c5c11855142e28583c697bb045c1eb4bd98a061c1a183c33f060d2eae1bc83b0974f11045934ba589da0f125bfcbdd07ad0fd61fa8092926724c449984a8964f2b3c28180270e162cdc1e34ae9809a306a573c52d04052b3e28185508e6b2f645f3472b964230aa392c4df03851c8e29c8b4a834f130c0d3472180a62f8a38ec54917491c6e0c78ae88e0f14b45bf470189fe302a37cc00d17551bde01e8ba68deb187456746f38086306a2bac5a70ae91bc60238be485cb014c17246ef80a62ffa319c6130c6506760c3819c836706240d941b7831206da314c6130c51067e0c3819e8dcf0c2c57341b9831206e20dac18903691b3e3098b268c4b184c31246278c26189a066c6cf019919fe367867e8ce71c0433946498e021922372c7010ddd1b0e38086e68ccb1b0c33246518df2194236fc6f90dbd022638d80888dc71c6c37246b38e421aca334c72b0cd1199e39586668d831cac37146bd8e6a1af235ac7350d691a1e38e86868cd71c9433540078e46001a277c70709dd122e37b848a8d7f1bcc24546bd8de2122a339c6f509150cf6360833c8ce31afc19e46698d7a0cf2066c6730199192633880cc811319a404440078c92001a328c651000d2f4e315851917a51a4e0c7869297cf014c5f34bb98a122ee21dec61907791bfe26d86fe962f0e6458b467d831e19f206cc19301b1173630d85cc834b063c0d241a7831e069a0d6c18f0359159e30e8566837f06440df41c5832207120dec191037918d630c86348d9b0dcc3664b3d80ce2cf2619c43108d92f6e090801484c7033c5ed425d84ba0d0c1314c31804e309a617c55d0b052bd61ce8af4985b0abc0854c2b8a8217c25bfc26d0b522dfa614c08f0185309e2818bca96af15241798b5696db2db4254843b81ae10ea612c067167d)) (q (ReplayFast.packedGroup 6 0xace1318a21157e0bb454c82b3008e316454e42b385662af455f82e914ae098c51083df0e950ba655f866905d20bb454c8039157e098c5108217058a2a74550852d0e8e1c24386870f0b3e1ab41828ae7040a099416c8331074a158c630801f0d311d1e1598abd04c628843a3830507be2ae400f80708e8f2afc1768a99042e2a742968aa1058a0ba401c86970d5e2b9c102826505b20cc41d28563159e1a6655c8bc104820a622b1c563023d104e06882ac85d32afc1598abd023e150c1768a9904c628840a683df1572007c28180730cbe2cdc23a83c7158e10f429082cb0bca2b2427d85b90b310ace1768a99157e098c5108413003e006c00c8ab914ae28c417482b28cdf07ec053810888272afc2958c610cba2dd460e84128a2b017c61f44139512001455f852b04c628841768a9918c219745ba83d708b2299c2cf8515153a2f9c16c8ae704ca1afc0d7805d0cc21a1c209866f15662d7c52b869914621d1c0458b5d0e97142c55c474794ce001402e801317f51a660cc86988d7f0174602814a8d3311ec0ee466f84c60c24118451585da31cc54c441388b20bb454c8263144219bc34c8a670826085c28a441384c62a741188be705b22d7c209469984c628840ad811715662f9c10b8a9c8cdf001402f805d153a299c08b8be685db001413181e105da017c11642ed957e0bb455e866f1462098c5108049154219d600e8b83191119be13181e1000a047c045822d0caf09fc06142ed83c2001408f82630a8601841ee86571462022c119822d187e09fc33182ed019213840e04663987e09fc09e80c88caf2afc08f800500c2098c510801d03c22a846448233045a1a3c61f830505e201c40228a668b8b30e432f450b8036307c3698c268887110c28545638b4a031a28acc571565104e3a38a5687eb19745ba8c1c85f32cdc023801f0a0619341e383c507e609e625884210cae1afa0cbc6df183900161318a21147a010c13c8ab9003e01c432e859f000a2a7417c819687230abc0f642f9800a2a7429b852d157a0f9455f42f789f61792161c379076909ce282801d0a5a010c32f865d16b2167c5b181ed0de62b9c102829d06d209c413986bb0d320942159c40b190d09e62098005153a098c5108a3d0cba167c1f48abf0de62a820d0c01b1795065e5f28aa08247010c0518ae881971bc4051c6630d2d00160028abf0146032a073c50d057201b405cc68b03d9028e05c8005157e098c5108a3d1542010c0d08a99003a318432f8661166e1a1c0518a6702b60fa40918ab9055e0acc2878a5704f2065c08440a384c6288462b8063000a2afc1318a211542068454c801d147a010c630865f16b231745638513166e02e409182af0566295c06780a31462039c62640a3814600cc55c82958a1e0e4213ec4e103850686002821b157d02e60028abf18de05340028abf147a086c54c812304c6288400f8a3d00862a840a68005157e01bc32f8b5904362a642878c4d017228c20cbc197151206c41d381da8173001455f81a1055e098c510801f147a010c0a68005157e01bc33086870cbe2d6459b83c7078a10f41fd8bcb14ae00cc10d8a9903d6090405c8b9d021909e61318a21003e10f41e340b99542001455f80b914ce053451e8197151206c40ed83a70197087c55940b9829a001455f8263144228f4550811f0a8a010c4f789eb00c6087c55980cb042a086c132827d04f22a6400e806d0cbe198459b8b590d5a3174563851302460abc1598a57019e2a241d3829503ca091c51880a315720f1c21e80b906ba077e2e282ac814700cc225801507a6028c08640cb800a2afc0a68a3d0196319c091c2631442010c00e806d0cbe2d640f680e78a1e31ba065c2f705f2321408f854513de27ac065835d04f2158a065c12304c628840028abf029a28f402180cb01ce2ae400f806d0cbe2cdc1318a21003e0f1c0d0c50f18cd039e1a182af000a2afc10f8ab300c6145410d8a99056a0acc5638a570076112c07340cb86860abc0918005157e087c559806304c6288451e8aa1008610f40658ab90a2a086c54c82b314ae00ec073c0b9002a0fd41e940cb887a0abc09182631442087c559814d003e01b432f8b5904362a64159850f14ae313451880b980660682025c52b183900161318a21154228f408f85450086039c55e80670cea2ae400f80710cbe197459b8b5905860f7422c8c2708ea295c56380050096032c0678a6702ba310a025c50304c6288400f83c7087a1a4454c8c89072200cc51840058cea2ae4281811f0a8a039c55e806704c6288400f8a3d00862a84038865f166e0f1c1ee8459184e295c642865d0cde0b0c002847f029a098c510804300e21984343865f16b2183c559821702ea2a645338a8916c606c414981de800b047c2a282631442010c240860f15661d2c0ba832714ce2a2410a804b0362099400280b88ceb039c1ef8abc81cf14ac1318a21147a010c63b865f0cba2cdc5ba83d701ce2ae400f850308f20f1a073c263144214ac51e8043154231dc32e8b75183a299c03183d708b219bc32f8b59023e15143078ab3042e0bc454c821516be00745b18c8904ca295c1208a3102ce11e401b840b01ce032c00280b9035e052a073c6750c9a039c0428197015d31de1318a2100e2000400e817118ee2a62644c5051899321e291803d07a5) (q (ReplayFast.packedGroup 6 0x104401c819503262d7413280170ab619dc35746f585e22f1a33bc5a7032a064c5ae80710cbe198459b86ad0ced1abe44a89a904960ffc0fb8207042e2014405830d131d156e0ca819316ba000c2ad80010cbe198459b866b0d5a1abc44a8c0313511abe2d38677852e092c0d0c88910f2141c0d0455b832a064c5ae8677042e05c42d3855b110e25fc12583ff166919de4748165042e263a2aacc8b10fe24e42d382970d561abc38983050aea24bc01d88d300020a660c98191029a05940a8892d11e20bc40a040bf991a1bdc64589230b4e200405f884d053219dc49442998dee200405f884d191a248c2d38c8b002e155410a86f5043e24b463886610d5a0a641d389108deb005c4268233126a0bc4478804500e2149c27f85a70e211556292854b0a7e24c449a804909fe2cfa05fc555191a1bdc4918c8b0b4e2ee434687150d5a32142ba8195032202fc6458c8d007606540c880c9068a0d5c12f818f11461d4c0cc88a88aab20041a2835704be323437b89231916125424e84a709461bd400b887f108214240f586890b3e155444085bf808e2f522aac55b0b4e21fc284801703d62d643858689068a0d4c653888f0a7e087c4438cab0c9616fc27e85130aaa226416782b5100d32ae2978ca987ca222a653c5270aa1200664686f71246322c400887f0a12169c00b81eb0d1a1ab464e8c8510ed200624a84a7191a00c4208834506ae097c37b89230b4e322c0ca819110022ee434687150d5a15d464280bf817e22d2642c26f052d20060188195032224bc1ff880104de02fc45549239272142444a801717721a3c18286d7190a00c401d886911d2129c24e8495094606540c88923048632960648b5a924705844914c85912a005c4d48b3387fe0f1237bcc8d068a0d5c12f84a70326063c24a819516ba00e420886f71352225447483ff04961f8c0cc89228def32342d38039005e06540c98b5d002e32141258b3310b2237437b89470cef09b42988047052e19dc10146f7832a064c5ae8217043625fc4d081650a4e1bdc3804b3387fe141c599857499471b5c1e24c858b4e00e4017819503262d74444884110f2141c65188810436223c2938c84994709b4298804704061a54650cb370341322e6508c8b11253286123824b126d327e64f826f04d6255a64fc4a7093a125425188ad04da2d6a64ec1950322032264dc0c9116132660ca8191019209946294c97871e0eb25f0c20317c2230264ac04900e1324e6228b62992301241334c8f80a61c1a646c193032a0052645c24910fd32160178039108221e42a8870f060a00040b28217110d31de04c819e98e7081c193823098df146c28c844c98db18742b084a898cf1324047808b09520d1c0d54c65895e1a62630cb2900662db262ec1d703b21cda09dc1350276005262dc431089d316611e828698af0e7c270813d0381313e27c84f10bc9310e1cf8129037930f6270812b037d30e6270812b03811bb637684e498431d640e5876e80eb16d403a4c058abe0fe25b6c4cf16d90cde18b8336975b14840fd4b7b899e2dea144c20904510a16144834b05091a4e07a8692958f0dfc5634bab8a2e07ea5cec4c315d52dee0798b6d870e0ec2580c64109d52af62608abc95b70e645894ac9851e08d42b8809904a12b1e07981a4957f0e6458842f785ee161a55ec63b16712ae625b862695670b242f046a785e2018c5a4468584ee1a14353433b897a111a15dc33b05752a762a0859a8c6712dc319469d870e06a219bc5d506c62a7436383ab06720cdc12882bd0d661a7254ec69b0d622a72550c3f108052a76128833b05792a661088bba8aef15ec2bb84fc95130e5c61e4a6786460ed2386c3850e19295e0f882cc947b2c043124a318ada0eac510caed0c4d27be1f8840081d3130c33e83b10066028407480148e1b130438649ed89860ec2386c6370e1906e626d80b7037127a6197807903011d2e61082308e8f10c4237442187e2108239ec05f00291c362be8b388d87137c2d0469981be0672338cbad076912ce25985d10c4919a608083b08c930e641dc456389862eaa223c4dd09d50fce3618730867b0fe4254431d872e0c7456d42ed840e0a02174c4c316610b8e26181aa85c30e5c19283b68567011c29b807316f60f5a131c50f1899091639e80b70e71090e021806c83b7059462581a38d1600020cdc48f088e2db208fc033021a063c0d184a88113197c32e8b590b3e2dd40f58be707ae091412182e305c20464338864d07e60222002c2e9000a31841598263144231946388ab2800b0acc0cd83e1157a19742cf81db05d2001408f826504fe2a74134c5370405076e159855918d9066e550826314422ae400f800505da2af40cd805f00ba2a74533853707ea0ba4630419b84c628841748ab9003e066c54c850f04ce076c5184267970631320edcab905da2af41318a21003e0ba4002811f0116318432e8bfb018609fc54e419b95720bb455e82631442007c15982e9000a086c1128c61153a2acc32e86610a6e167c5ba86871892080c10283d714ce0994133826905b2116435f81af151205ac1d381db0336313c518419b8566086c54e82251566167c1748537040a0b6c6248a6704c6288400f89e913da06640cd8a57067a00e40678015010a001c22d864885db0f9415942e98566098c510804918b5) (ReplayFast.packedGroup 6 0x53410e88530002156c32f896916b2146c1e683fe8063115400b814d061220e40c2852d006223dc0bb817510a6236402380010a1625a401e8603056224aa037c09f12de064c0c8806f02820bd42aa406f991a23dc04f896f000601bc4a080318a5a11541ab8345092a128c301897b006215442d2860912ee25f428c85c10c562e042f08103058e113c12c83d10b1100c6385870f166e0c1401888530bf30574000406f843a01ba2aac60312f501be037896b0a9625bc22a801711ee1274251885302ba15544b4855b08e20f722adc217000224ac32f8b3716b211d41e381ed12ee10f415785190bf115560228455002e00f401d892b11b2307c32f8b5903da0ae44bb860312f6170417985f280df005c47b896f0a56307402886dd0dc22cdc332803110a605740374031806200b44b48c3111b11156281850512d200f449543ff802e00f401d892b11b207b415782b90bf225da17bc62b06ae0d145e9858d03f2096204fc1950326027c00a41f78092079e0b88072817f13dc2c5409f813e0fb4429409f813e14e400185110aba13f41f4896907ca25ac05f81618092197c32e8b3716ea2fac29989770b8225ea04fc3e912d20fb44298017000614441ab83450b76027c01c82591256143c05f865f166e2d645f583c5078e07b44bb83fb087a0abc17b40bf800205b448a409f87d20fb44298975110a0d5c1a6803f04362504141809f07ca25aa04fc053032a064462a8c9a800732340438973110a000c04f896880db1a2c036409f8062214c01d88d902ce00f4495809d83462ee2001c087110a25cc646850707fe02fc126892b007223640178853002e0f1436a86d90cda19940b0806f0006027c04e416180722364017885302c2245205fc495094e0efc2088087110a25cc1ff8c8d068a0d5c12f81e7007223641df8495094602fa0f3c087110a25cc646801712560ffc2838bb90333328c347409f83322452043cc8d002e021c0f389a503ee2194017802d191624dc47383ed013e273a0fbc087191a079c4d28893002e115449b803911ce15544e7855b03ee19dc4f041f7993a09fc0fb89528cef16a42938ba68ab7021c64681e7134a005c4498455126e00e42aa89cf11ce2304021850a8aab269422a893711ce068432e859f0ab60f944dd85550b8b06540c885370de22f822adc0470aab086c4a9445584c61a3c1828455139e0f9464a89ba88ab098c347830518fa01c463f88c1008e278464e827f12a5079e449803d1916079a1f0c04518d1079e0188865007a24dc01d88e7002e0f3c1e681a10cbe19745ac8b7503d6079c644850d055e273c4f283e113762fe42f285c113d506860b38000810f32341a2835704be129c24a80870342115401884110ab61abc1f683e7134215544ce455b8496156a2aac5090aa9115664680870342129c24a85c5077e0ffc20884548b8b1abc42c850907d20f7c430885d0aab16ac2958c45177111566468087068a0d5c12f81a104961e020d0c017108200c4017802d1112322c43f8879013e0fb444740bf889e1104407409f96c61a3c36b8c26810f323400b8087017e222c0d0888f09fe1154645887f013e1a3c18283df000222242408b2e88ab005c0c9819516ba00e44448879184e059c15bc6d90cca00020d0c087195202fe0438c8d002e0124038865f166e2d6405f887f0a12027a05fc193032a2d7401c81a0813f322c0f5887e810f02fc6468017068a0d5c12f809f056e0124043809b117a327413f894f0a6e326204dc0490b5613fc2958b3e810f01241258017010e11542aa89a1007a00ec49a88e317721a24346868f000e19b4182809b01ba01b222ac5ab09fe14ac3888c7c856f005c15b824b136e16ac22a865f0d2a1aac14b82650b8a00ec4708c9d11722ba4121894b02a205942a2821511fe0bc44c145c5894e1254208855b1339115627f84a70326127424a84a3032a2cdc5ac8bb912662d74599899c856f129c24a83df08220adc595824b0ab622d215bc0430aaa268415b826b15ce2e3463e42b7808626844a384ff04ce24bc10b860f12fd07de023852d1931027e04f8509189a1a3c18280bf191a005c0ca819107ca099c63e8049008e032645c80c91295027e05f824b191a005c1a2835704be129c0c984950946065404f867716ba00e428b81f7044a104415b845507fe25fc4a388dd02ca011c036865d0b3e01dc4d885c1089e179222ac80508aa235446e88db008e141c18c85c500d911560c787e3092a128c072844f101d0ade24a84a708220d140c784a30c6a115415b88050fc6204440785d701ca23aa15bc3ff12fe26b446e85b7056e201c2b688088cef005c49480470cee0fa44978507078a19ae3698070813f02fc10d809f0b4f06540c880c984fe032204fc24b191a005c45580870b4e197c335809f0cef0ffc1f4892e8b4f010c2bac01700e115561ff8b3a817f0d5c05f8265191a0d1412f8555002e19dc2d38575108200c40178889191621fc283829703d62d6435545758b4e092c14b86ab0e262d642ba8bb90d5f1abc01e803110991abe42c802f125d19de2538495112a21a41258031082226a42adc3ff0f0115561ab834d017e0a0c1328c8d002e156c64585550a1207ac34686ad052e16ac2d389d3112a0f9464889be8ab70d5c1a680bf050632341a2825f094e064c24a819516ba)))) (q (q (ReplayFast.packedGroup 6 0x16b40438063120e1cac232800485af1bc42d64119812a0ac4024852b134a007c41e8185118201c400389730cbe1974182805d00be167c5ba870f120e254c22a8c1505ae118c26b811905f10b2602482b1134a007c0c781950322224c16488c101522cac1fd805f078a03144a986d10fc7099440042c98562269441e81850092007c038865f0cba106420a8b3716ea31ac22a42b185621f8c44942b187d6219416488e702ce0ac449b819503262d7400c83df137601241f489cf0a5601cc32e859f16ea3074483805d00c623044a98ae912e50b261588937007a0fa44e78193031e18244f2844b07a10ac61f5886500320ac4473803b07d6219400c83e9139e0b2430489e485930ac447383e9139e064c0c7844b021a0b24401c60f13150ac61f5886507d2273c28283df13760124295883d030a307c32e86090c1e180c5ba89e5131627ac22a8c1d08b20ac45ab89529003167c10145b78b4a16dc56789ce8197010429b82b3120e017406588c08fc700dc2058ba08fc30d5c1a2818f032a02a4056803504b51e560c9819500ce00523bec50f00522e0c0f547758012000a27fc4ff0aa11c564df871392120acc4ab471189760dcc31346d995c20eb20d8c26d180e2f520cbc0070362210c0cb82650d5f064406241979086017c427806110ba14dc02e88490082080c0cb86968363001c357885d00ca21244298067109e09ac1a680b306ae0a040c8884b03621da2357c00710961b6403186af109d1b661ea849d09460644424846f0362117c3ba46af8166001c0fe834d06ae0a04429853700822f9434b841b0dbe21a41eb853308b221bc35688610c122f8c43546ad8b6e031a159c15d08be0aca003c007010232321ffc4a7093a1254251888b048e24ca1a9c92904d622aa17bc55d17dd0b561ab834d0db109be196822881bb21cc315886a812f129c1ab849d069a1254251819503220a0c652403f82e2236a018c0190145001e01f80310d5e223c4308097000d028e0518bd4812f064c0ca8015007600e44d0893504c61a3c182800102da246a003c007007e1abc43083ff11c6125425183df089e00c444783df1342110404b893502ce00640c780010cbe198459b86ad0886306c4eb80dd01321d7206ec195032600544e9803101ba327445e826f03e6200a06ec0310006099414b85a505ee277a04bc0191859001e01f86af10c200c4447801900060d5c0c98345032a26dc1f78b5d0812005412c803b000e17e44ed83cd1702277a003c8e3126a091c0248019068a063c1a989d705aa143415c80e7189a20143f080dd0d12025c00346f792ae252c36ec41b11591abe1ab819503260d143578b4f04b11b661418c9c8dab006400f88888d5f0ffc35746d3868a0d341da46af800616ec0188357069a2cac14386af0d1b1a34369877f051e1ec2369c28d05221e1a357c03106ae0d3414383450f32327c10f83b48d4f2d0c2c2468d8f2a1df4149878e8cdb106c45a419988360f9442e402384c6143c011819887ff0ffc3364677803a006443f466d800600fc018888f10c2006443085550a4a150c2a28a9b129e01c432e8c990cc7167c37888bc8bf301245be8bf88b7b16d45de45558b6a2d2a1ffc00307fb16d43914279885a0ff413c42f385e208ca10ec99d125e068e0248c8280df15045a5403f8062000c1ab8193068a065401f806f1082216428d8b5d04b2213463f88690aba182443588730c5616cc2c241038a862d2a037c03100060d5c0c98345032a183c304860300de2d7412c81a3020622644c9893b0cea31fc023804313e6256c46382f3187d068e44e893d0cea31fc023804313ee257c2d388c8820706540c98b5d03462e04450893f0cea31fc0238102834706540c98b5d089608744cc88a1127e0ffc0d18c88843b18ac2de821c87ff064c0c8814d02ba059c46782f5028108760c9819515f21622037c495094625fc4d689b500de26c201fc003077e183c3048603007e1254251885510d621cc437806f8a322e042e0862b1566113a01fc0030062180c304860f003e087401f86d1166e2dd43858c1500de2b3c2d2855b07fe1554024845508fa01ca2aac55513850ffe1ff85430a8e27da2adc04700e101be01880030c1e087401f8b370e1630543018609077e125425185250a5614b4037844d18de113c2aa83ff0b6a27dc4fe898f0b8218ac5594555893a128c4e3894b0b821c72037c0030ab601bc2da83fe843b007c30186090a06197c1828b370e1e0f1c60a843d08f2156c2aa85250a5a08742d98a01020627fa10ec50304391556182870f182a007c281865f166e0f1c21e855b0cba2dd456784550b4a1554037455b93ee27f45c089f28aab150c2ae83050e1e305432e859f0cbe2cdc281821d008e2e64101445580920f5a1ffc49d094606541ee83ff12be11c44fb889d0cc631f446443ff96ca2d2c2fc8908807f007c28183bf18620f1c23a843d007e00040b68916807f0004038814d007e011c0c7895b17fa235201fc00102ba05340c98195042e0ffc01f801487ff063c0c886a702120b2448643d18596043210ec01f17d60f141e383fb087a08745a589f2843b146408189f7181a2802081c5190b822e044fe8963013f15745c8406f938e272c5c089c28063027c4b780310c1e2592018cc8d00de027c4b78003006225042aa8455002e) (ReplayFast.packedGroup 6 0x68c001855d0192103410e40c9806a00dc0048095094e127424a84a30482032459b8b5916c624cc107892e8193032432f8070819306540c88049008e010c064421d806a00cc01b80950322087432f8071000201240238045029a26744708931129623fc28181db0dea260a10ec00316b20acc46e821d125e169428281ed0b0e0ae428c89ac85672d6459b80030a060f1c21e820f11c224c422181ed13860abc0718519000217942c383050b82169438789c70a522b3a107c503030a012429580710cba2dd41eb83d10c2a185c32541b1831e06540d8411980122caa037c0310326063c0c8806f041e0acc16b89bf0a4e16a408c8c150a061c2c3878b37060a0f1c0388001087a0104022814d11fe0504178898302ca2f7c47041198006064c0ca899d006e005408c804119010b5e04a8003030a063c0ca80490a5601c432f865d060a2cdc5ac8b750e1e0f5c17a883f07ea0f444d482d7081e2d8c12080ae87a3135c28183d107890fd641f84d7012a061401b8035135224e42818c5f07a30fc463542f5800616a460a80cb006e00d410e42b38006064c0ca8017003e007416b811908361cf4159404b84ae012a08cc4a7031e127424a84a3032a24cc08c899c85af063c0ca89a9023224e2159c18f032a22d408c88aa841f01bc10782f48363005c0d8420f80be2caa037c357069a0a0c037896b12ea106c35788b08363007c00e8969125604662078257015d025e0238009002e3262037c06f008e00c404a8185023220fc0d18009002e00d4038893904e6025a0d1c0cb000504660238003031e06542d48bd503621a5c120830500e2005c025406f8062000c0c781951282252c4ab85a9034624a4034c257006a012e20680ae8063001c02082d700d2017c02e804b006201bc440894b11e6006429583f500e101be003806900be012c16b803100ba0104296806f0daa006400d8885111621ec08c889510f2323c5c78501110e2fcc44c406f800e017402080710cba167c573806f04da25ac15988f680df001c02f805d0e2900c6003804112de223c4a7803113a5012e034820f00061574003805d00be0b5c02083d10096222c4a588ff003201c432e859f15ce2f241328a9d138d012e003804105ae01a402f805d0006157410783d1009601bc08c404b803201c432e859f16ea012c4798b8715cd0f464db888f129e240c00c853705ca01c44ed865d0fc62a72107c5b50005046643d888105ca2272034c2d7041e01a408c89b682f315142de4119917225ac445800318fa19742cf8ae91296001c0208179111622e44df8c550dee085c307898280d30b5c003804100d214ac1e8806302320064038865d16ea0ffc60e88a487ff001c03180030836012c0bc8908823314ac43b887b07ea04621e8c52b000e01040018357069a0a041e88019110a21dc44086f308361a5c44a86df0aba16d41eb8a9d08ba22721e8c34d06ae0a0400380410006129c24e8495094601c432e859f07fe22c44568bd516b617e4464854107a223321ffc007008201c432e859f069a0d5c140800308360ffc4ba855d0b6a2a742fc897a87ff000c57486f70b6a031a034c007008225bc44788bd003201c432e859f00d2240c031894f072314dc3784069917a001c16b806b02220e4403443d18aba16cc2cd43918006106c4e985450aba16d45b7420f85ae001c0208357069a19dc038865f16b20e44107820905010e464db896b07fe2d8c498420f800e01ac116820f00820b5c1c883d105f2068c17a86750b5222521e8c5bd00050e46003806b045a083c03180410cee000c038865d16ea197c5ac896f126a223c45e890304c6099c20d8465134214344e989db179a275a17cc8ab083624e217ac96b1162106c4ba42758a622f54101827511610b5e1a6800700c20d5c033828100ca010400182b107be0b5c4ba89411162315444242d785ae230c45e88ad17b222d216bc1190cba0c142cf870f05921bcc63189d28593253c4ab8c15128d0ac62ae85430b6a167208cc00118fa04620bcc5450aa905de31f84230b05055e22586091275046643e815710f5032e2068ba0810f002401580068007000c43283e713760fb44e7852b0326064404386d116ea3074301890713d6183c02b898b05ea05dc0a04087800621941f689cf0562269404389370a1e00a40c9818f078e2f2c21e88e7005a041c0bc880280070ac44d28087126e143c01480cb0cbe2cdc1e3843d0cba2dd45ac8003137601ac1f78beb17f227944f585130b820e442f240cb800626ec02482b1134a021c49b802900e1000e15889a5010e24dc0148003019601cc0b6891e8197032c4738087126e0ac44d2850f00520d6c2538193031e1274251865f166e2d641e381ed087a0abc086811f0ee9000e06588e70082011c4a987950066000a065c087126e0ac44d2850f0052059c15b8bca810f021c00480350005021e15889a5010e273c1f683e510ca26ec00f8049044a262c10d817100e625cc4a9865d0196167c2e24087810e21941118802810f0ac44d285030326063c0ca801f010e26ec00a804100ca142c48388e702ba01cc32f8b37078e2fac21e83d113c9021e024852b0562269400f8503107a06141648095023231f432f865d060a106420a841b166e167c5ba870f13c20f1c1e284550aa216dc2588459085a1af438b82d712a6)) (q (ReplayFast.packedGroup 6 0x132c272411986a20d040f8825a81bb0d9c25940cb8976067a064c581077902be01a825703f5027e28c809e812f007c281852b012e01cc32f865d166e2dd41e3847908a9025e295801f0a06120423e8b7f078d021e06881de80eb011c573406f966e2d6414a406d807630da033c0290a1e0f1a032c193032a039a025c51917a100c615c81ec802f0194018804b032e000c1ab818f069a1034036828100ce21743ca83df002e00cc01a8859108a2134056844104822cba033c031009601bc033819707aa01d4646406f800601941ab834d00da0a1c2da855d050200c40258197081a144410d83e91802160c4268859048200a4597843f01b901b603280310096000c036806f0b7614fc5de8843033221a2037c06d0062012c032884310a6065c430806f10d216a4293841b10ba1e541ef803310b22e9c4224075806e0fba037c06d02f2000a036c0670062012c032884310a6000c427826b009a01b442e82690d2e1b7c20d853310d221bc2da8c2280db213c42983df053221644348bd907ca2182033c04b0062065c033800280cb00c4025819700060194033c00901950196018804b032e0644060404b810e000c03e80cb000d0106014850f03d500c601883e5000600c4033804b0b7601b403281a3000e0104038865d0b3e01bc02f894b17aa1c8c4df406f893a01b424a84a70946000c018806707d226740d1888b00ca012c003804100e2197c5ac8263126619742cf806f137e09d410d894a80db000c018806700da012e00e801f031e06541f486d5009624ba036c0670006032c001803107fa01b2037c5390aba16c41ab834d16e214e42d8855d16de001a036c04900e219742cf800700ca00c4037806d00c601d4276852f112a099c10d82f880eb0124038865d16ea0f5c03a845f121101d620d845f114901be02480710cba2dd42cf800700be017403783d700ea2f5422f88f280eb001c02f805d0e2501be297853712ad01b61ea86f7193e09a2032c00300ce01944b580490062063c0ca83e912d201b420680af0482095c10e406d803e25ac024849d0946001c03885f90cba05844bd859f16ea14ec3908941041a018c23785f680cb01b403088b1069a019c3ca83570502250402380310a7a000c032888518aa01ba032c06d00ca23dc0ae834d00ce1e541ab80610502250402380310a7a000c0d880730cba167c13a806f97ea25d2036cc8d00cf0024003803300ce236401a892b006e25a4018806d043e194c4b2406d80ce0024003803712d200d4495850f0066236400b8941008e01d2033c009000e00d40198037002e00c403780970192046410f8157009201b40c281a100ce0be20d0c66d135106160048007006623a420d88a280db263c20d88b280cf019c0b2806c82af2674470893100d2260a064c031012e14fc5f68002812f025c037800300620ff4004894b12ae0b5436e409780de0024018800303fa011c1fe82d5193e15d432e859f17aa080c29b89be80df0f9401840698a1e076a033c50f189500fe01f873f01c21d5a01fc0e501c61cda018c031007e25bc03389a1003e01a44a780c9136e01bc29b804700e2025c331865c80df00fc034894f008e00c403389a1003e01ac001806f00e224d432f851d04ae07ec59b8231058a0b1c471844313ad032601f8069129e011c018896f00ce268400f8003031e0654064800900c201bc45e8071126a197c32e8257166e167c0578be507f62e92064c03f0062064c0ca80c9126a039e01a8014819300c4034803f129e011c03389a1003e01c432f8b370a1e01bc0198bcb11c501a601f803100ce26840c880690f2a00cc01a88e3126a143c0ed80c9130e011448186f5029a0004650865e819300fc0188067134201a43ca8035126a143c01980c911c501a6001818f032a26dc07380691269039e0248067134201bc01988e30a1e0124064c01f00eb01c432f8b37179501be03389a10a1e007c0c7819500e21df432f8241166e105c0574067800600dc2078ba0807f00c4035800300de00fc00b801f003a006c3ca83df019100fe0378031000600fc03381570532019c001840d0f2a169c01b8033006a22d446e892f008601c40b3865f01ce2d6403a89ac82af00c4037803f02ae1e5401b8033006a25a44d485a9041d055e018806f007e019c1ef89471656011c0388969193e0682033c003081a02540c2818f032a0024020806700c202bc12b83df125e01c441d894704e622d201fc06f0062000c1ab818f069a06541df803f02ae002402080610502103415880af0482095c038877d12560d4c0d04157807e01bc001815705330d5c1a682b116560a020abc03f0a060efc01881571282011c64680330a16236210ec77d1255055e5958c9f02ae010c03881a18cba0c142cf870f15ce0b220abc8ad02ae011c383403f806201bc3ca80350066152c2818003007e068446c8c150aaa23a20d0c1a10cbe2cdc618407596c61464120807482af129c24e849509462cac5ad403f80120644385870f166e2d6418283c700e20004022814d02ae233c37a803e82af055c14c420f832224bc46e85051352149c2a8870b0e1e2d641828b6b00020f844bf814d0dea23ea0abc0e303d9032649788dd0a3a095c0fd82c5046101be018806f0192005c00f801d0036000c0c78195081a02bc12b892f11a6146c0ab83d28193) (q (ReplayFast.packedGroup 6 0x269a28ec51d0a421c04296860b12b91c06380860b13cd05de46088cf0c1e234c30e861913022b3c2d285ab163e266c0bb898c91a714ac296894c919f187430d852309fa150446348cd928a23263028960918f183c461c603132d2306460860f1321230660a83eb0c1e260245ec59f15d2256420d894c8a03140c28089ae8f6f09240f543a987521f1c2b987b6875315c42b787b8866b0de40d241b3871e0d8414e83a903661b1213bc38d05220ebc19a82768c630e3c26a8630888702dc22148b986221c8245ac4df07360702459c01f0a0e0f1a0f7c50f03dd1a2e124868a916305c40b48a08915b006403848ab803a01c2454c537172922960ac8a0c879313743a341ef83de0f221dbc375020e0eda451c4c30359228625e8ae2913b31bc2c1861d18210ee61bd863b077122661b382930ade288433343ab85260eaa44ac4af0ec9224e18583aa911f138c322473786c21cda445c36b03390f8619383e0812f012404b41f7803a07da0cbc1cd032d222625e81de8063009401842c186d60b021a2c357002e15a41a2825e8113014c044414780ba051a106c369041922161b28884910f0dbc0cf47dd88fe1f72442c617033d220626a877a8acf2c743194197871e065a265c3a306b910562a584fc8667103c20a423f847e159a083c349067e0b3a055c4cb06650036009800d0155034e0698106893b0df412d849d04bd21fe267863490fb15f41c0487b86ca067a43cc5130a2e0b3a43bc78b0f320a343da4873872e0e6459e486f8ef621ae0e7874e90d30cb407d8ad2817f13c405f44158a361052432cc5d0eb207543a147398e721dba430c12b08dd217602e805f0b61216661081d703a21d423fcc4ad09561fe242ac68116d1214e27c84f10bbd198e1b386630b2909be0f8826e84a308d42e8857304a1213e06e836716091ce63b3828d0ed11ad635a81cf03b21dba35ac73903a21d0a173c011001204320d9c395031206ca138c1fd1606199a0d9c6810d6a1aec0d9827105cd213603a8b8d1881212e29085e08d1701cc34581ea909313240d5459b83e6166a336c0a501e206922e4c00b0cd90ffe1ff84a8855b1724156484595da1c7a421c4e1179d20f62b7883c857b0d8415e48418ade09d241fc54716ed20f62e986228c530db4314483b96da31840854839963e30ba064c3850191203e10b825890170e141ae473d86d61cf2404c1f504b9201e12c855d0a3a160a402c0130022030a279c4f30bc1200e01981048b97172c21b82ac90030aac17f47f1840e0e7459247e380260034054479586da0d4a15dc3150c2e0aea3bec02b01511cc61cd8b128cb312ec32c422b84561cc411847758732299a0e2c39f03891cfe2e08c4f0be51cf658c86c70e6f0c5c1d64731805e2eb2353c5190d4d1c8e10882808cb3196458344b586d612d4072819c8e430e2c1d64717805a041238ac4f10bc11c4e09082ac8def144c2f046f580aa030a32cc7310cb20aea379c3e708dd1b7601a803305991b560a5817c8d7b0a1c141805f01811abe007800901550e061c085dd098e18d234ccb4907611a161ba8b9a8cef0e2c1d4466f88620f2c5a0424d953e2a4c1268a2c8b0b015406044c58a3a161209cc431098a0f2c2264133827204cc00a42a78c360a9a336c009018519a62e08b230bbd199e1b183ae84a30dc41288bc50c51110e11a844280b308ac1198059042912ce25982508a7f14fc10a466395da0eba0e2c4e1027a0712329c5470be5110e2c884428c970e6c58846258942124c227461796060eb22fcc4b50bf1185625a83650bf303840ce45f7825a2a622e2c37d03f2166a2dbc37315e116c615182fc8a5f0dcc25d852e8b5b070402e81c281fb0df407e80a50349015e02b81408b4f0e6456e459d846608ac02c8bae8b37029412c459787160c3c1d6459586ce18922bac64514e5155602a805d02f911ce09783db08e51046247849f082114be3138b1d019514a630e823b06b9049e0938bda8a17064c1528af289db12ec1b984ed0339118e05e846289ff078416644ed963a1b32259c69f0cf512760fc8ba28833070c045841885eb156417a449596060eba1f0c55907c1122e1c6838f0fe111961a88343059d118e05d801488871bfc1ca868488830ec40d58033015510fe0d583b100662ed2216c1f104590a9e153835c883307040e1841780ba030a20ac03707a507a65ac81e887ff171c27e43f583e20bb20edc4c903b50f86103808304610f46219844c877b0e2c58240a78706029c12f42b386fe0aca1a9c56d15710d361e5845285f30dfc1d842f5810607c411942ed846e096a16bc5950b2e13f216ac0330cdd066e24f819a85a314b427f42c9831e319a0f3c04703cd00c628680308583075463242bb86d61a620c5c029165d009e0138bca809b01345f240cd831603320c6c18d0ccd07f61b781fc81970dcc06542b98052317a134c05304d10ace264866885330144232429587361c9213ac36715dd09ce3018ab684d70de40d440af8a3a02ba043c2c1010d01b628f806c849f0dec55e421d807a2f02107c39b1871083615d824e83fb12e463b41df89be13aa0edc3b10356022c5a241b1841a015411641a3870203ec2ee82d081d30e0c07441a18416165c592419986fe06a20cbc4d9022a06d20c2c2910e3d05e61ce82ec82c30fc4258848a82af) (ReplayFast.packedGroup 6 0x26244608549012f181c4ee40718c1e00f403888c10a92085c46140718a56012401e8217012e260404d8071159d026e00f8c0e812f025c0b8852b0db6115422c803d013623f4467861b0a920bec2fd409b88b2186c14c8c13136501c62d282dc807b013401e807110a2026c4a480af012e253205fc03918f102be30e84a506b6126c249860312c220fc29080ae813701c4100803d0136253424d852309261874252835b107e258429285fd12b9026e038803d009a214404d80190036220c46b840b00da02be304895c813701c4100803d1286013442888c1044a186c30c809b12aa102430480bf12ba10b442540a38c36194a038c04d040201c401e85250c1221b2038c2010a4a00f4038859f0e120804163851d03fe1a5c1828047115a14b430e86190a0215442d280a30bfa226c26289e6814700f4038859f0e12028c29685510b4a011c10082c70a3a1c1c0ff8697060a22b436f88a908b20b9428b85f50a820c7c38080af112d145e30e8619000a227c262c25709890b9630e85990a2e27ea163c03d040214942998201007a01c434b83050b3e1c242928047115a07fc304889b058e02bc4f340a380e21a5c1828695166e00f410080a30a4a140402382e5003e0f1c2408c7485cb18244d740a38c36186417283df0c122712038c2010c3618641728201007a028c28e85350e1e0c142988047040200f4051851d0e1e0c143848b7517aa2ba4296820505b201d413289ab116e150c5e488fd00ba15344cf88a908b22d7c038801b11bd153630e88dc8a8726ac30e88d5136514d6280804717aa14b410282d900ea09942a885a50a8617f42a6801f00ea0a442ad865f166e14d45f8454d8c3626cc58d89aa8a87031c4fa45358c3217542e8883306522092299c60912f1149630d861905c9028e01e82010146147630d86190c120b944bc441780c2030a163c5230c3a186416381f113ce226c207858a85cb0b1c42540a3808e2f5401e8ae9118201d4132852d01461c243878305115a0b942a185410a3a22ec4e4888d1792022c20b89008a3b230401e852d15d2011c5ea80a30e121c3c18288ad05ca15045ba820505b2080445484590a5a30746208bf9121e23bc465805d16bd0b965ba88c5112e0f7c04589c117f6307402e890a8147011c5ea88c10a4600f41008225009a187430d861903fe028c2a089e30812162c304842d109627d2051c8c105ca150c05142e591820f7c2a641ff8b560b42051c8c100ea09942a680c70b4a16e42da82d113e100f61008225009a25c44318951014614cc01e88c10a4a150c2a089b913ba0b9448285350d2e1bc445f851d03fd14d636f8bf88a670804112804d10c6268c00f80a312a207fc34b83050ab507fe023861d03fe277429a8203040a09942d18543137214cc37086650ab514ce2f588a883ff187430d85411636168c16c826503fd028e1008225009a218c4a8804712e227545ea8697060a028c4d18531803e156a051c951008e25c44ea8bd50d2e0c144568891006a1b7c29883df1372106c60e88bf120a028c28ec05d0032006c4488bb311c9028e4a8804712e2028c4ea45178c3617c42f9845905b20f5e39a88a8874f182c43642df8c0a21c216ec1471335080602682310a2e154c0bbc61d0c3613f20a3c34700ef0d3c30c83b50c81014623785f4809f21643bb87af03921d7a026c22700a201341f389b8809b014411381770b3e088c4c4821912a225c4027890516ea014c29b826917ce22a45ea804d04ca0b6403b845917ae2752027c61d009e312416e8bd50a4a07fc28e89d480a305dc2cf8223043218741a7835511b2051c17e80510a5a2ba41d3861b0936128447c88a700aa080448783e7120211bc02985fb17aa15044854201893612842f482df0d5211c4100890104da302c48543a7809e31245e4820317aa26444cb826511a9014610c8355069e088c0a382fd02ee23645ba83590c36126c47a83e711a62534028829907ae258422c85fb0a820a0c45e88af038203120a3c219028e0f9c4694147844605dc46c859f0c3623241d38ae9040a0b6403b81470a8e11ac2fd414796ea167c5ea820505b2080c13285f50c3a11641eb88e280ef05dc5ba822300ee265c1f38533130901de0bb859f00ee232c1f389c901062dd44548459028d0e9e4648219044605dc46c8b7507ce25341eb8459074e236c46643a7928a0d641a3849b069e124c14188bd12b222bc2d483b512260e9c0628419010606ac43287af08521ec2466c21904462332464c8c916ca2382471c8d51381238610c822311b223841a3834f076a238c1d3816f01061d0a464c21904460f9c47088c900a6239e30289c891c72464029891291c32614029894491bb150c2d141778446089c0bb897111b3183c4b341778e12088c10c822702ee26244a883e713721aa4113821904461c240bb895107ce26e429b805313ba236410186970dbe22a422c88dd11b7150446d48dd86b20d3c1418989068e0d3c1da891d074e1e3a46dc61b0be1236611389dd0432254430e826504da275446ac5410b45230630e861b0a4613f228ec2650b4505de30e84a506b6126c24981770a3a148c41f88c68a3b187428e8945130214b460a8acf132216945cb451d8c3a129430d835b0936124c28e883f09fa150c46088cf8c0a26ca460cc150c0a27ea380c9e3182a))))) (q (q (q (ReplayFast.packedGroup 6 0x148c1f48a85081216d42ae85830c122a443158a8e815f14b40a3409f860a307a029c3e9150a0094018c0af14d100960188a3307d22a14526802507d6014c002809f0e162d646448b63144e090401b840f1769027e50a802314da2a1404f8a7f0092180433a85a9144e2a340458656813f008c5368a850406152c13f85bc80a728540118a6d150a00940f085ab05ba1a3c5ac83050e160e9c318852714ba2a341798514806307b40918a69004629b41f48a85149a00940218c7b0cea014c32f8305144e00145ac870f0a36103c1998b6300620904547809f04072a3429385a9074d014e0918a69149a009402982dc82472934091801b03d9048e09181ed87d62852091c3e9150a29340f6816514ee085c0918a6c83db090c0f5ca6d015f085c3c04089804629c2033c60b151d008e0338a15004601d61f38a7e80cf019c542802300e70f9453f406780e629ec2878047004629fc296831500ce1c1c002826505622a32039c02307be29fa033c04700ea167c2ea40538d1e0c1463d40238046014c02ec3ed1429014e011853700a6007402e8a27004202bc284860504ca001417b8a8c80bb007401183e914f6143c02e865d0d121b4463d82dd03d60ae4519800504820fec2dd405d8a6e014c2cf8bd504062a3413286ac8047014c542850500462854010805c80472a142828c8f124a249c0398c890d121a3c2cf8b750dae2ba445483eb09ae29ec011827900cd01ce542805d944e141429b8053124a249c0f68a15003a17542cf839100ea28cc132808b0186017452e8205011201ca2eac01d171507b628285370f0e1a2436887090aa216942d5800515220fac53d80290082019c0f68241087a17545e98a8e8f0f167c6288ae9146518163028b8d0b7d16ee2dd8bb50b12318405647818c1e29da2fec16702ba29343328a5c8a5f0e1c43f44438ada14ba0cbc361032d0a3e14784428947011c456419b892e066a0bac4bd0bf902fe0ba80be86d30da441e426785262102010c02104cd066e251819a8b9b0aac2e6475f8d161bea3a4c61910150af625c8884853b0c2c14e82bc8e6b16d4142473186ca12e40ce471f8b9e1c7a367c4eb08521902167c2cf08aa0b322a0c367062e15043674617895a165230ac3650c2e1852392c4dd08e11c8e26a84af02ae0eb238fc0db1141091e2568662835b133c0d6416f952a2a7c1238a2e82c7058c0b6816f140d05660b1816d02b2280a15dc36b03a60aea380c07f03e608a2378c5dd188d1bb630385ff15610ea61d487810f0e15b43c446d9801e002405441b58db206d2053c581014d1b861d087248dbf033c1d846db87421a52171c28d0e3d0a561bc84c305c60ec445a866505291aa61b38a21075d1a5626f872515ca0702345c6810dfd16661b2831b0c2e166232bc05f0cad1996045803315c9162e0e1833f0355027e04f855d0bb2162a318c1510c61090e5748b8d0485065e0e681968c93137461945b3806e0ccc1e9851f0c6901c62d980708c63007402280728147186c24d84a10e3a231a037c0cf02e600b403740518936128405180508c4f186c2498619094217842c6851f089d181602388aa8c0314ac1d34019803202ba18ac5ab0a0e00a41248c92832f0c540cb45fd88621132285c25f04b6022c5a74351873a08dc1518af50a1606541a286dd002a2174391414f86a20d0c166406580ca296c5088151149501965b98a07029e2832003c065000d17e60798a5686030e7c0948321060117c61cc8b248b3307542fc456786f22a220fdc1fb0465156e1bb87308a9b1bb40fe4549807a0d641a3825a8a8b0d9c1a94197832e2b8464b4543895e0d94318454195da325a0d6c387035914d62e885308a670cac1dd453186ce28f2292c4e110c114861b385968a3b1374236451789ba11ba13ec39b04f9140626f84c309d513b61d08c3883df00a40f7447588ea16da262c56703f912961d081c088eb2c7438844558b9e036c2764415812a14ba1e1c5090d150dce0228372840b167c5ba8bdd04090e9e282855086e700740ad807285cb0de432442df86e215bc256862685bb14243db42c787760ed41bd863e8137026c4ec42b786e62c143884299937a1174002426d938211744fd420180ba03020a3c26d015f011c629409b8c1a2622038c4230c7d013643287490f5e074c3af403d813600f410d8071015e26e44b68217130a013410089c1028e3052100c61d0a8a16642dc89cc815f00f410d8217009a02bc290809b02d6007c4c489d902e20adc23a416b8c1e18244ca409b82d601c401e82170436267c4c089a3015e148404d416b80e200f410b821b0a4623040578549130a239c4dc41478e1e0c14000816b123102be30e861b0829026e30589ae809b01c401e82170436013430e861b10c6215c42f854b015e13f2038c071009a026c42d803d0436218c295821710ae186c30c82010c1621b443a884b0bbe0b2c0a3843d108e16945934201807a086c026807110c6085c42b80af8a420e9a04dc03d043601340388863042e215c460854905bd01c601e821b042e01c44c4809b0a4218344ec409b807a086c10b8071131201241ea861b0936128404d89a3015e2764300871d13b902be00f803d0436085c4c4861d0c36186442585df03e20b2c21e88e502ca01cc32f8b3711660f0c4e883fb0b15026e01e821b042e) (ReplayFast.packedGroup 6 0xfe2044c33301120c62199c089066504de09f813700290cce18d83170f9d0c663ea831910310c8e417881d0ba2206a18ac2db0706120c0d4874e86270e0c0c7835d0a5208dc2d140dd8f6a1f2c06e87c0861b13c429d83d307dd02be30c84e10862210c05785d90952151c2f9864f038a0fdc20b4289846e0a220d6c02d03590c160858015014206b217bc013086e0cf2144c3830b3509f623f883480f308dc57f80790b8a09f203cc32d03e201e414441e581420792179c57d16190b7623f82bf89061f6a14ec2a90e9109f60508014808f0e0c2478437008e0ec4052810a83ab0fe427d84f70be504ee2ac842c826b13841d081c3038204d423140c38186072c09d87648187030c3bd413b818621bc09d826b05b504ee06187b503a21dea07ec3db08dd030e27081d50706030c1d082370386070405d859b0275030e0ea82dd09c20e6c0e0813504fa083c06180fd0539030e1cd85ad0706030c20c800b00920cd207ec4e10736070409a85ad032203f45cf841916620cd424982be85bb0b74178c7b503b21d3a172c06100290b760ea81e705b711fc3e042d5870617e20eac1d505a31ed4167c1d70ec90756107876503aa1d3a008c0110012042a158c15114a501a61b2806883cb029400a41e383c6079415842c98b8e10ea162c57f0af213f215cc6d901810ade19f8418830b0c440c242b5870619b2158c65109dd0a761cd82c284ff186c5b041038986040a13cc3e9089900962e9802484d3020c639412187421b840e0812108c5098e5b686651651027e2bb809e84870e5c19182c284430df40f882a3059d086611b87f102f2163c0598420842f1b1439383ad0c1a185a053c237014d081631e82e484070dec544411d86ca072408e84d9036907fe2af8b3883ef037c18c8afa83eb2bf414e41ed86c222e20f5c5130a2214ba0f3c1a9067e30e2077c0ef16d903fe045817d0aaa00ac00a40ef89c210c407780ff03ce0b2409d801507b602ba0f3c4e1086213240c781bf0386162c09d834f1831078626784310bba040422841bd8c660a34422418b8742118c0de4161870e133c2d981ad007601b41e9851b0a5d051e260863b09d5048e39486790b6e1c7c3664103870619f405083b1014a1b6a073c4c10c6e13aa066c30f03a6185205fc3cd18b5006e2fa801a81730c4442740b58ba2198a058c56d0e2102be2708746813f08dc1a082a904b6039c586409d83e21672044c31106260c343e8408586ce0ef42ca4075898218d2039c4df02660702038c363075501be23f87fc80d312540cf40678526150a02ec46108ba2982029c16d1431012600a8105021602844244047870606aa022c349161d010e530845d14c501062ac822c803717ac00d4031816e28d2014c1cd16d1009e2b682b6804b0c5c2984023895a1aa2010c3a10e91007e0fa82ec803729c4010870b003629ec0118a15003e1c3c1828c7b14662d640128a6d000231c42fe8a77144e085c1318a6880430084542801b14f63054546802514da008c50a8027000a183c53b8029008601145198a5d05e21452014c021150a183c53b802514da008c50a801b14f600a410b8a688053007c12483c30902062a013c0210036008c1f785b50205009600d8a7b004628540108a850a0614b40238707151a009453f8027159e07fc2d281030009009e0118a15003629ec0108a85008e1c24387859f060a2ba463a84a3146617f451340258042008c00d83d507dd008e0108a8514e2009c5368023004a29a2013c021150a009c2958074804f29c40108a85004e16942d485ab151a0014548855d0c122a3c28c862b00e2160a013c029003629ec0108a850a06154400d8a7b00422a14281870b166e0f1c21e870916ea0f9c53f8609004e30745478a4d14ba05cc03780cf0d2229a2014c01b14f600a410c8a68804301740108a6d011200c41128a7680630084536801b14f6007c0188697060a079a018c02114da011c00d8a7b003e19ac039802114da011c00d8a7b003e2df40108a6d17ce0b6c13482650dde00c453488a90082001417b8a8d0b7e29c2020c047003629ec00f850711660f14020865f03cd010626b8a5d003629ec49289270782009c52680410072193404280b515ca28ca020c42f019a0582018c09f004300c4526801b14f6086c534850f0442285410f8a7714e20f9453f80490042289c029865f16b20102029c01b14f6007c63d8373015d010600d8a7b043629a42878a71044228541f28a7f00920084513801f05ba01040028241081a30042dd8a8d083628ca018c01b14f6088450a821f14ee086c0348a68803707b400d83e915090076286801d03ee0ad405c401b8036014c00d840b0812289c002803114d202740a6815d01622972018c1eb003614b401881230cbe19745ac8b7500ce0f2c1ef840b081229fc5138005183a2ee452e80bf14d1048e0918089811229a2058c0cf00760f2c20584070e3602c2091c0310036148c16284a3144e019c1e582d5029a0002033c01b00a701b4029403194e2153c0358067144e08c41ef8a7f009219d401840af94ba1994519406794ee006c205806d00cd027e0448a6c8037006c538402584461e0200dc3e90036009453482230f022a12029c609151d006e50a83e9150a014c5368047149a006c0128a69015e2a3409180050b560b4404f870e8247)) (q (ReplayFast.packedGroup 6 0x8c0d282f9033202141de823f03a21e641ca868b0d8a0b8c10b8810810b0cf4042827c83330cf40cc827c834b008c05781a5056610ea0d2c2f9067a02bc0d2882d010a00c43ac87b3098a1dfa0d2c1990679008e12382f90f32029401181a505660b7a0d2c1d708aa10f43fc87dd067a1dc4018837f01e6069404a87390ee609443b34023814a1e64108824708aa0cf422e82f500461fba22ec2f9014a1fea22ac7ff087b0cf4042806e8877072c3f3442f839607443f3438d88fe204a17cc42504210b7e0eb87de848f02943fb4211814a138c3e180310d1a0844123885916f613342c4864707522a8a123c7c300621a34271857484231f0c018868d09c61ad42ba41ad81d6060a06ec4f90e29029606e8247014a083c0d640dd848e0372052c247014a207a0adc21102ca056c5244153941e286c0a98a08848f091c052864b0f690b3e2f587a8857f1d843b182df0ea5091e05284830fb20e6c56e41ad88f6208206ec4830fa502963cc87a5014a0cf423d847f0f8602143e040b588f61f0a052c0dd016a0cf419680a4816b02d42668aeb091a16840d687ca83b30a343c140b5848e02d40ec82b308fe1d1205ac38d016a120c39d40b5895a02d415982be848f120c3a641ad8f161ea40d687ba81bb0b3c06e812788f60ef206ec3a510ee1f2c1b383a5071a0ebc12386c70b9e1ca423d87c3067a03741cf80fb086230243dd40a581e62b1c17c80a50142123409381bf0dea05ea216c1d30cb106e61ca81b888430e3c0e484bb11310c1e1a08306883f29140ae8a04847308e4254441b8afe176c29744178c7214ca207c561172108ce10e8232819b0e2c066440d86de2b22204c1d304e1101e25c82ba87e707cc0864069897201a21eac32d15a503de18b807081d703ac07b8014866f0a4c2b88336879f0c4408e41f983f200520cfc3f30c41053e0f88aff033e11540a743c7870a15fc2898634853b08dc1ce829c878b213453740e58f9a1f5c07287d087832c0c39843b385221f1a08bc31f0b61045608b81150ed9071611e81c480371f0c00d87a884e315c41498270815702ac1d94339879e02042ab83ee84e30d8c1388339078107161ce8b92809307140244007807a001a1e0c1fd013212ca1cfc7cb0c661e2a1b5c36b07f10e4e3b280990f150dae2b2835c817f131c05f40c9973e032208ec393023907de1b581f685ab0cb416a4073873e01ca1dec0310f8505e611b8178833712840cd435183ae1c8a0d9c30b036506d61c781b4862b0df41a8430f871a0e3c3f9423f86ce0d943f4423b861e08fa011c38d004508e611c823b07f1008e146857300450b8e1c6828d0ccd08fe1b2872081c3038440d41bd86c60b8a0d6c31106ce06f2061c3f7047d00ae01581ac800f08dc00340318062030c19e837715b50ab600b82ad0689030e018833d05b6030c107888104d6225418a84e487231e6405b877a85e71a041798798867b120c3a743158f321bec34082f38dfe1dea158c5ed100108461588a64813f0cbc11840078422027c003835c85bb17c435e880e858318bc2bc833c855b15a43f0409f8556084c04f429781da060a122c4f5164507fe0f8814f15fd07be21a85ed0b9904ee1ae813b055a11c20f6c18300da0fba0bfc8b102fe286a02fc05f00aa08c20f4c4f1186907160c98b54833f07c42328afe82ff059c52940478862011a09dc4a10b960d72064c01503ca024a018c0310f6902be23f8830813b1d7c1d94085898e1bc2018c031015e04e40428031013a02ba018c0af0062030c0428265016629cc2d282af048207c42ac829714d62a1c355850503d1021605784e3010a223a018c0c9006202bc09cc2db01f619ba064c031015e138c04e80c90c8621f416e40c9815e00c4447809d87f60abc061824105ba11fc09c83cb019219ba018c0b300620bd4057408585b621f43214031862a225405780c3033e02cc0bf813b010a315c062877b00621e62042c87d0ab2027454383090f521f2c30480848277030c0bf80b3033e10c409d8c57038904ee06180af027613840e2c0c5146a120c122417f815e067c059887d02fd067e18a80c30eca1d3c3e08799071a16620bfc4e30c8504ee2368b3d07ce04ea064c2cb14fa07bc53540b389c610aa057c31501862254059879d0eb20dac23f87ad08620ecc37d86fd0d0219e4360872911160b040cf80db0e86025433787ab07e22c1c3d98385098e114462d83bf080215a459c80af0ede2c341c840af898e0e1427181910256191417980ae8167030c3d2836101660324381865b062e325c3bd40c9862a0f02059c7a505b610c418a80c309c6064427081ff016618641c284c7095203241e086fd0e0619e432d8ad5058207b40e280db077a023c2288c5b025614942f383f90bb20f8c2a3823b0be60bac0bf43c189a622541e240b383fe1e9416d8431062a225406183c70df61bf438186eb0cf2196c56a82c103da071406d83bd016619bc29283d5080e0f043dc440789a60fc420f43c789a60f1606184e487830f043dd41ff862a1d92087c1ff021d0f0e23f87ea819303242128644878304e422a866e877b315c3a041c5838a1ea2010c23700410eae1b383650fd90e9e2f285c308d900fe01f875d0e8a037c3d042f5865a0bd21c8c6ff0f1d0dce1c78736866b02dc3c843338af22b142974319811e) (q (ReplayFast.packedGroup 6 0x1e7a090c42d1045046e3b187570ba6046c3b0856d0eb5046e3a7835f0c461cb432a861108fa17a43e18307027a0ae206fc759174600cc01b8327163e190408d80df0646163452c411b88a62c842f040a981161df2020c03504aa05e404582070efa010201ac179011608dc08d801704b600d405440178ad215ec00b800682371fc40bc8207046e022c36c87e317461df428581f301eb30bc288822c81d308dc4038b0c813b130c575809c81cf1444617407980de0b541528078815f05bc124824b145502661498363097202642b883f108061ba432d86a1015d027604e8165001a1f0c26e84c30d9d038e07182731556181c56040e38b9e17fc139860d155902760b2869d001a1f0c26e806f16522db404a80db01ce108c3da878b0f761f243d283370f8101be037800d0f860594074812f13d101be0b2842902ca01bc261800d0f861374580407b87661e5a037c00d0f860594074838309860ad456b81a90cfa13742d983330c32003c00687c3031e0fe423983db00f602741f781eb07fd00360068b9d00dd003600687a4816f137c090400d83ae0034012c42902c900360b281cb0c3e190428080b7004a00342f587f510560e3c23c826710522d1c40640b7804a038c006c16508b200942fa81cb0c3e190426185d3159a163407a8b470d2622242758497089e102c1f5800d0d5e1b52012c02502ca07141ce86c309861a7407a81a90d2619041a184eb092e113c0a4851f0bc22c8435e402582ca2e7401287a480df0acc0e7402588f201bc0b28025031203d440b406f88f202dc08d802503960594361818901b603d40ec806e8313130c26f81a7056e0ec208dcb47038901be1b685d300de20a205bc02502ca0a543da402583a207145a383a510ee02dc0e581d1061e07145a3811b004a12dc21387ba82370e9434682750f9215bc3c540b780461ddc01181cb03a2122c0e7818906da184c3c985d3062e02dc5a386930f0a025411a828d037a009413a86c50d8e12142b586810d461aec34d86b1031a06e45e182a1053e083408d859303c5073e01181ce83a3072c3da826b02ca07441bc863d05c211642fa82af0c3e163416787c1018a175c1c88a4283a31e640e881d784d607120e8c1cb06da1ec423c87ad168e1a4c346877f012a08d457b8368839f11e43de41cb8f961a740e2c4790f8106be20984ca82cb008c3e240d98c32062c06c41278e521512003c237073a09fc16b8237073a09fc5928213000e15dc12d4023867a049c01140e5858a0bb206cc37d064203640b282a3187617dc0fc40e186160d8433b40df81ca037c07040e38bd6209a06fc0df01c61f920d6c12b02f90696190831483470d9c5184165864205920cec159083d064e0e9823a80cf0e3c033418b83260a72010c191004104a630c82c0821f124408740ab83260bda04ec5470619008e011878a805f13143dd402385b6008c0c5819d039612bc26a802f04d6139437e86790156221a011c425004500c621985e08047068c16d83cb031606740e584af09aa00bc135802309ca1bf433c8031013a025406d81290d4e0d320d1c7c9033a062c017837b03960a3c56d8798833b00bc16d826b0ec9055e376800481ef033c0a5402f8f6a062c26a81d1005e12ac01187a502ae0e3c0e88736816b04c4382402f805e1eea037c1f500dd02be56c80f680df0e2c449402f805e0b6c07a866f0169019e1ca8814805f00bc033876510b201bc26a80af0f1501be26984af00de1d9a033c4250f6a1d940c5878b005e216403387c8831700bc3bd406f80de13920bdc10d03262efa094c411168102ce0948712805f11ec16d878b0f86083c0f38765005e134c057402f85b611ec3e181e70eca083c3da80230f4a1e2c18b802f084a1f22057c4af0f760b442a640ab87261eea017c4af03ae00ba052c4790f8500be14980aa804702bc01782f1004500be157802f014a0e8461c80b4815f0cf4325802f8ef6062c011802f05660744057402f805e062c01181af10de138c0bd8799099a0cac1ba8023039602cc3dd418b8046072c3b2417b865605ec1dd402f805e008c0e881cf03162dec3ec418b805e10bc011402f804621ac271832b082e00bc0118b7b042100be0d18349058d008e1578023005e21a419e402f867a00bc079c0f307a900be017838c80df1bf433c81fd0ff500be017806f07860cf40d2836f033a0e3c1a8831107c2062a0d2c3c3033a11fc0338836833b11fc19e8abf106106660418180831711fc414417b8d0a190a0b2c2a30bee03ac06cc195038902f605d80bd035900be1d0833d02ca0a8c0948301064217dc5dd8213187216846218497017603ac0bd80d9031600bc5f482d282cb0e8419e8c390035056e2b68aa082a7056c0a94139949e059450b409d86de12bc0ce40858aa6155c27e40318e5219e444a82bf0196221c3c4402388f61f0c0118799027202140d28375067a0cac0e58031013a02ce1ca81890eca1e2c0798ac7046a02540cc409d83960cf45bd8764810b008c09c84ab0f320294059809d010906663e5839f0c260dc42b98198810b085c0188085067a09ac0374217882e0cf2059c13907f602ca108c1cb078504e619e81390f750696052877a83331c9c39786bb0d3e0a6c27f82528047008c3e140858ffe1fbc26287de8047008c0d28799010a0744255809c810b) (ReplayFast.packedGroup 6 0xfbc0b086490792011c0078b4c80ab0f7c0b2806f000e056c19880550a7a08c208ac2cf022a298a072c1650c3201bc26184dd07b603940bcc33301560c1202ac16500de001c0ad83310112029c3a786190206130c02a84dd07b6039419980ab107503960b284dd0c32130c0c7841b0862052462d84a909fa0fdc5a2405582ca01bc0a28170800f0594003818b00de05e4131883b02ca062c14481790fe20e0c3868619031e08dc1ce827f031204f4395830301ca076c0b28383098601540d881ab0762095c0a8852e81cb089429c80e4831b19f40b2418982ca1374047417182ba03fc452415b82ca0e641dc87cb0f4a059456b87bb040a1f2417480950f2a1cbc371815a82470e5c56f8a88800f2b5c00340d1845208c401c8baa80a32edc085807301a211c40288152822f11f43e140ff82da01ac0b8815c817310dc28b402f874a1f2c0b284dd013a1d9425d802f0ef6064461c812b0d8613b461e834f07121ea440285c9011e0c443e0853501fe21da017c3a502ca02743b287cb039202e43d481170f16062401740b983920e3c1b38165117202e436381230f81045e1d28165013a1d940e484bb0a82045c3d2418982ca12fc3c58189084e1f220c4c3a502ca02743b287cb0b4a108432081df0ef501be5ce806e82fb007c2c4800482a702d40a9404b86ea0ca456e81f1020e012c33840a582ca0ba404a856302021eec3e084b1014a18f431d87c90f96056c2b685d1033d02960b2856302021f042618447014902de261834f068e1a541d8407f80fe02da008c32f0022158a014c4db005103d63018aa6803b2abc54b8a1f1576007456140b581ea12a2029c3310112014c05a414f882a053a0b7c399046e0ddc16e416982d2181c2ff8a3882d3290c3068a3a801b00343e14167811a059a07fc4df032230e40958c3d0b92201419f834b069e03b4196808f021a05f407f8b88811f12f42188747011e12a2076c12b033100c625e80ed079a113c018845282cf10141fc405d88fa1d3a021c04308be01720aeca1102ba296a0b1c4b7034504f65a8813c80f30d6403c401f8ad2007a0adc4b702b50526263814882bf11a41644019868e0062094c581025105663b281c90f690556211816480cb01943e4415386d612a20a8c3ef084601b2032c5910f31008e032815f004502060be8080829317641e841438982059209ecc25182e0a0209cc2cf0f8504ce05b8164811f023c17241218fc6200a08cc4311139045e18f8220810302043a740f581220d72049c23d18b2024c1408b1f1642103a074c3a902ad039e06e8be881c3071c32c40af815e093206fc64f018305d401d88a0817707c412d81190dba2e7a05aca7502e2284a02ec05d154902060ac819d02ce0554505407986ae08e2039c431086e042a027c4dd028d01361c7873c808f11a40ea84a8808312f427540358226073407081b30d8a122442a4023804605c40b48a02804728340b38a46803f0ea4127816480330d5401e82cc802f15b423a401380460772003c7f1000e004c00b803500321fc41038007002603a400f837706820104111864104ca2a1c52783c5142d01061ce82d917760bfc5b286410e56116454083d714dd00d63f88207000e004c01a80e9003e0e0c1bb8341046e2bfc1ce80e707da09741128bbb05fe190402040198fe2081c0038013006a03a41c18341046e2bfc1ce804701ce09741128bbb05fe00642f1404782f21fc4003801301d2081c01a8047070608dc57f826916f20412023c0bb00e610aa01ac1f3010200d2020c0190e9e178c09c8a78806b03d412e401f800e1fc400980e9070608dc57f801f01ce09740f98225044e0e74103834105fe2eec39580b50e9e178c0b1401f800e1fc400980e9070608dc57f8179040e0b64134874f085600d412e822d185e14641f583e70102007c5bc810508a62e1401f8a5514a211f41eb403582f21fc4009800701d20ddc134842b03e6018400fc0bb00e5006659081311855005e41c825c80271fc42da839d000e0d1411b87f1002e0b5c13f8377034205dc155831315fe05e412e81f30032004c05d801f064e088c3a781050852013c3218040803f05e43f88007002e0b5c1ce82ab0032003c00980bb040e0ac45dd83e102850066003825d03e61fc400b82d7055605e41038019003e2eea00cc00704ba07cc1ce8345046e1fc400b82d704fe0ddc0d0817705560c4c57f8179040e0c9c11182650b7200d4099830700e617b40268c1714522a045378a170a6e006201ac5b90e9e007c5bc81050852013c5278a5f02a2285a00fc1331611005e2bd8808800f05e40458035031e0e0c0238017003e001a023c035051205e4045804702660802023c207073a045c02340618e9e1ed40e6877a808f00d412180470f8601e43a7816502061ed43d281970ef5017e32085630c7d011e1ce8207006a0a240bc808b026e045c1c180790fe2011c3ba8c570c82037c02f883905d9017e01a828902f2022c09b8383046e063c01e80c100c2017c1758477023713740b240df806a0e0c1ce8207051205e40458137022e01e43a78237031e1fc4073854904b60d7411382250552054c08580cb86760592020ca1702ce293a01ac1790fe200d41bb837d04aa081c054822d0452010406f83270e9e0c242a780950236074c3e580cb0cfe1ccc09080b1085a)))) (q (q (ReplayFast.packedGroup 6 0x177c074401180b20fb40c0812503060554008811b00da02b40198b6701e6047a036c04f00b20f9400c8553004a0fb40c18181024a04c40aa80110236017c2f9806d09f60fe4005810d0057169c015406d8752000c254804707750166041832f02aa021c02c8869030602841f78c87020e01b41db408780b20f640c0846b026204bc0c180e30596021a02cc0590302060c0678011009e046c2c6808d00be01bc0788b67023e057c071408d8b1a033c086803b01720fba02cc15500b1021e2d38215045d01b60c18181025e03ac1ba81310022021c0aa806c810f065408d83ef08ce11ac02380e3010e02d202cc1810262060c03683ef08d6038c0438467025e0044027811b004a015c07d80cb01ae03e414b80dd032a030c2548319011a024405a8377175a024c02c4091830204bc14b811b002201b41f7846700ae06542548091011a032c012846b01c6035c0c180fb067e21cc12f822a80db0604098818300da00ec07180b701f6091406283990e95031658a81fa816f00ec12283d2805702dc0128065018a17a401540c5804a0cac32580c50776012418e80c710d203fc3348391146e183451f40ff86560eec024831d004a031c4348ab50c1a2b2c4298155010611cc10a826f02f902de32580c5063a009406388690f8617d40328139148211e419a87fc805702dc18e813906560eec023811b01fe0dd4588834910f20d3c32580c500921b4c434802b095210d42ef810a81ff180c01280c70656181c55440b7804a0192028c0ff00a20f9c05b811680a322940ae402d80920144016410b872205a2008c347002100e60678039002904260df81c107421722081c765038e1dea073c3650369034e21880d281cb07bc27e40df85221da2057c2410b1202b405740c398da030a01ec03d032a2c2a06bc62b0b120ab4064c11b0191028e21880a28193015c08c40c182b21dea05cc46b01c501be037816480ff01fc0b240318062059205bc3c902c9029e28b816481472ffc0b2408f811e0592050c15102c9027604e81648137037c0b2409781820592027c04f02c9010602081648113051c0b2407580ea0592042c6e102c901f6280816480ef05d40b2407391420592035c88902c9017e174816480b71b0c0b24057897a059202ac4df02c9014631e8164809318ec0b2404789d2059201fc4e702c900f625f8164803314740b2401182ca124c21180250032004421f803d018e18642c48048807b0d3c012861d06b2186c1408287163e2e42008c165008e124c00c83b1035600cc01284230c32028405b8011007e152441c816e80230594249849b09d6009430c864102ca124c24d835b094200641d881ab00660094063806f008e108c01e83590c360d3c30c825b03d222741948243002217cc02887c307ba0194136404980ca0ea44f14047869e0064161803f82ca186424d84930d9d006630e861b007e02140b286190936124c27580250c82108c023801900d60cbc0f6816b013500660b280470c32126c24984eb004a1904211832f00920fac02a89890c36126c1a7861906aa1284306860713b2277438e801880ab0d3c30c835502d6231c051801980aa0bf409881730032039a02ac6190cd2091431280fb05dd01260f6816b10c5011e0b2849b092613ac01283e7008e06045b288c7012e2622023c619065e1902021c6f704f100fe012803f02ca126c249807709d500fe0b2849b092613ac01f80250c320ca4320403f82ca126c1ad84a1092613ac0128423007a0d6430c8641007e0f9c1f58043008e04840848717113a113406780b904c2039c3e1801f0531011e30c86270c4a2e14476403f8e9e124c25080470c4e0124228803e809323440b68846808f1d3c01e835906b6126c249861909420484084889d04c20ea4433816d1241010e06d8625007d00b609c817c80570f9424c402383ca0632003c165000e082c10482070512056c0378383046e040c0c78089066200ac0168043093e12841ae827b019210dc06b84390bf6008a021c165000e0e0c103810302b6082401680430bea137403784c3008e1a64237404782ca001c10385f502b600b40378331011211ac1f3817080870594037833101120e0c261869902ca1c94011402b82ca01bc003820905120e0c11b834906aa01240234023822a1f0a003c16500de1d3c0b2806f000e056c198802b004608c42ac804300be05fa021c16500de001c0ad8331005608c42ab82890112008c08183e502e20fa40a28bb709ba01cc23682ef02e900b60b2806f0e9d00ae0b2802b02060e0c26181ab0b0a0a140218ad70046001c0ad806f00aa0bb4111802c80ab1cd441c404380b6302a016c089008500ae0b28007005601bc26e8047005a01cc379404782ca0e0c4f6402b82ca01bc1c1810309861b7c02b402382ca001c0378103004600ac02b80cf16d900ae053804702ca00ac03e805507920f8c1ec80e480ab059426e861900de130c0bc404782ca01bc0ad833101121d3c08187c3028a17d408a402382ca0154037800702b60cc404480a70e9e0e0c30c81030986063c02184dd008e0f1c14482290046042c32484310a7612a42f98457021e052437c80750282003c094410b82ca13740378383176e228c12b852f0e7e0e9a011c16509ba02e401187470215010e3e181450bea010a023c16509ba186403784c3031e) (q (ReplayFast.packedGroup 6 0xa4c00987ca803700940068155074a00543e18027032203242188057071600043a787c90f76008400d854500261ccc148865b0a92064c2548755046e0e840e18135063212740168096803700543e1801707160554000874f0f761d8c25c82bb03261e8c363801b0d82028c1df89ee804f00941d280150f86005c0aa80010e9e0c6c3e487bb00521e2c01383ab00c2165c36386790d821ca42a287790ec6044c02384b90e62121c06d8401077e028a014c025071600043a7831b0f920a4c03880130d8a00a43bc4027804a055400a87c3031e03241c580010e9e1f243dd80270a8a004c39982910cb614840e687690566001a013c0010e9e1de40e6802715a21b14014c6810051009e012838300f60fd40034021804a190403e401f80121f0200bc02502aa1eec3e485710f16002400a87c3071600043a78017003e1e943e084070eca001c07787990ef60a4401a401f804a05543dd87c90ada1f2a00dc0090f7e0554000874f0f76036c080876303a60f040c94017804a05543dd87c90ada00242b487cb07021f0200ac00100b9004e012815500021d3c18d87c902c61eea004c0530003000402d87a9004a00041d280090c3e1904017806b007d00261d28001013a1f2c004803b0f850026012800100ce0d9402d87c902aa1eec22c82cf0bea00243cc81850d96031c03284d713f2007a004c7cb000200243d2886900890026012800d0002055409984a500ce1eec3e482af08f202643e0878b079a00840a480b2800300941d2809d0eca05543dd87c9018209c43c5800100561dec0098385001208dc58682590ad207c43d28373062e1b1436386eb0cf21b0439884b501b61f040aa87bb0eca12e43bd84db13de08641df87a9014604743e14013804a05543dd87650f921f2c0268017004e1e9406d830903fd002601287c900120a443cc40098012019c1b283a500560ebc17986c480130e9400a4001874a027400d815900360e9404e80c1001a0e9404e8155010600040df804b0101000601283a500c6016c0368059010602740aa87e30db202b409581390bea00040dd8ba3006e022c0098237027a0fbc19c821f05060ff4590850b070a190437b8009170a2b32009c00d000206ec20c400180b604ac2fa801b02721f0c088806301060534042802502aa1eec0638065144a27e400086610d0e004c3d287a90dce135c00f86b880b3009402d809d02aa06640768059027217d404280c700ca2ad2031c8690ef60cb4076803e80b319940548182808b13b401fc1c50f85006e0128155074a027405680950f921eec00d803f00b2019c1b284b900d20af443d829106120c4433f873306a6018c022805b01b2037a022c76d0f1a01fc022403f80ce0e3c0aa83a5013a02b400d87e30db202543dd84b9057a21ec184867b0dc600fc2b48aa08037055404a87bb00360e3c03382bd062e1e92033c3a5013a1d9200dc095074a02740aa87bb00b2019c03682bd0ea2016c01d801a80db0c4418b876b00b61e6a033c025074a02743e481550f76019c188831700c6110c3ab4067804a0eac0aa87bb0f920eb415e86c7024e1d8a02cc3a507160162031c77900b61e9a02cc02b00b61ea202ac74f0eca03343d4405389021d3a027c4090ec901363b2804d0f95007e372801e806305340294009801200c2023c1c901cd011605e80848087015c637403f86fa02ea015c0470ef500760398077079a0f7c2f1801c80330f7c00e400d82361f0c006847d003100360068042803f061c25c83f1003e116c339400d8056019c08d803f001a009402a84d101820e440db86830d021a9436280448057009401587c8808f0e3c3da402b8f6a05543dd802b008e015408d803f001a03043e184d109360f3c3d481a50f4a0dcc36286eb043100ae0238055023600fc00680c10f1609c40154047823600fc0068764808b01541c887b50f92019413b8798808701543bd403f8e9e046c08b403b823618640c8812b09da30f401d8109100a023a01ec3a100aa0644145804506860d640a94037806e2ec201dc11b028618640958083165a06b461e8109094a0cb40bd82e7185100ae0aa87ba803f0fc420e401d81a6029a00cc0110e9d005604e80c10023020c00c809f0056010c00c8011065e156c1194011802a00441978ad30302018c07b4015864a0eec01f8043064a060c2b3831d00760604067810d0896111402b812d002a2a241bb821d068e1b4c101805b072e009401e8449113a02b45a983df0126031c00f801c8087004400c83ef184a027a016c4fb09e500661978155030200440168183033600641bb8b1715120ed42fa839b0d7e042a00cc181002200b40c1819b092e02240128589003e00640ab402d8022009400c802d064a080c0068a8902460ddc10d81550f1605f430380ae805b00640088043065e155c0c181810da6003406781550aa605dc016855b0296011c01f800f0db212a460286b6809700cc5d14043865e0eea00cc0110bea0c94544818303020ddc17d8018803b019400e4019863a0342008c059009e004402b886908620f941f480430032170403b4011865e016401283ed03020494098812f0306055402780110b1201bc0258b17021a14fc380401180b200941f68181024a060c0aa804f002201bc1bb804b07e619c2008c0590aae00940aa83ed0302013c008815f086a) (ReplayFast.packedGroup 4 0x1e92005c00d05b200543e1801f001205540008431002e006c0a1800701de18640c884a909ee0fe4005800f014601dc2ee85e2801f009400682d9074a00543e18009003e001c0aa80010e9e10c40a18619032212a427b8319002e0f642368b1b0e3a00f4032853b07d600c400785dd0025006e0068431179e194c2374017804a003400a87c30012007c002800702aa00043a78431070a06440a1807909f613e404d85d900e603bc30c80ab020a0a9c1d08065164205241f483eb001e004e3048a8b02da288a007ca8302da2872003c3a5002a1f0c004801f000a0b64000801703c2001c1d1818f070a10c430c814302aa004c27d85d902921be400684a900f20fe40a9813b001e035200bc0010e9e0c6c3bd81130eca136c0234013886207840068007031e0e1430c814302aa01e40d78b6c800b0034012878b0f9205543dd8293071600043a7831b00e21b2438c8409074a00543e1801f0862002430c8143002e0b643b2818f03c212a419885af0a9e00142af80430b0d00161c380f500ea001422b84f702ce2ca2004c02502aa00043a787c90f76004c00485450e66196c29081cd0ef600941d287c902aa00043a780130f7600242a287330cb6064c29081cd00360b64010805480371d7401087fc801300243df4013804a0e2c3e4801b0f16))) (q (ReplayFast.packedGroup 3 0xf6423685ef0f51000e0658025074a19040068025000e1864218805700020e94065800b001212a40ca800f17ee000a007c073012e01dc09b8018800700940aa87bb0f92000c2b882ad0f150026012800d00ae0e94000800b02aa032c003861908621d3c18d87c90f76129c0048381003a18b432785650186003c09f8137017e00cc01c8261009e1e2a007c00d179e0bac028400b801a0e9406580070c3210c402b8155031e0e1c254800900ea193c0618c6117521104011813701f9002601284310abe010c5fb80e4800f1ea4002c15500021d3c3dd838b002a1f0c004801f000a001c077801700160b141c08765080e) (q (ReplayFast.packedGroup 2 0x143d285d302aa1eec25b87c90ada18a439686b300221d3c07081f70ef61ea462b8116800b00943e48001000601243e581550f7602943b280b10e5e1a7c2b680110e9e0ca42d38799081a1e2c56e839b0206053a001c0030f82000400880528007003402040018f6a007c000874f022e003400284310006) (ReplayFast.packedGroup 1 0x1281550f76000400180490f9612dc3e4856d000a1e942e986290e5e1b8c003876500be02545504007804a000400180490f96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20440 : (runProg 6 (evenMask 217) (s20440,get4 s20440 0) p20440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h63 h64 h72 h80 h88 h100 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4045 u8 8) u63 63) u72 72) u127 127)
  have u81 := (R (R (R (R Z4046 u8 8) u63 63) u72 72) u127 127)
  have u33 := (R (R (R (R Z4047 u8 8) u63 63) u72 72) u127 127)
  have u97 := (R (R (R (R Z4048 u8 8) u63 63) u72 72) u127 127)
  have u84 := (R (R (R (R (R Z4798 u8 8) u20 20) u63 63) u72 72) u127 127)
  have u39 := (R (R (R (R (R Z4882 u8 8) u63 63) u72 72) u103 103) u127 127)
  have good : Claims4 f s20440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5422,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R Z6710 u64 64),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,(R Z1945 u40 40),(R u60 Z3056 60)⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z6050,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1195 u88 88),(R (R Z7460 u64 64) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u60 (R u44 Z2258 44) 60),Z3460⟩,⟨⟨Z504,Z6260,Z504,Z504⟩,Z1409,(R u49 Z2524 49),Z3763⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6496,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u93 Z1533 93),Z2780,(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5642 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1025 84),Z6876,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R (R u39 Z2001 39) u40 40),(R Z3179 u64 64)⟩,⟨⟨Z281,(R Z6098 u64 64),Z281,Z281⟩,⟨(R u29 Z1261 29),(R Z7680 u88 88),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u109 Z2323 109),Z3534⟩,⟨⟨Z539,(R Z6332 u80 80),Z539,Z539⟩,Z1442,(R u113 Z2557 113),Z3861⟩,⟨⟨Z714,Z6546,Z714,Z714⟩,(R u93 Z1593 93),(R (R Z2838 u103 103) u127 127),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5954,Z88,Z88⟩,⟨Z1095,Z7168,Z1095,Z1095⟩,(R u44 Z2151 44),(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6150,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1343,Z7840,Z1343,Z1343⟩,(R u109 Z2358 109),Z3595⟩,⟨⟨Z559,(R Z6402 u88 88),Z559,Z559⟩,(R u93 Z1485 93),(R u113 Z2612 113),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨(R Z773 u80 80),Z6588,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1729,(R u113 Z2921 113),(R (R (R (R Z4888 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6006,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,Z7344,Z1146,Z1146⟩,(R u44 Z2199 44),Z3353⟩,⟨⟨Z472,Z6198,Z472,Z472⟩,Z1374,(R u109 Z2421 109),Z3651⟩,⟨⟨Z576,Z6444,Z576,Z576⟩,(R u29 Z1501 29),(R u113 Z2719 113),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨Z883,Z6674,Z883,Z883⟩,(R u100 Z1847 100),(R Z2994 u124 124),Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5441,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z968 84),(R Z6763 u64 64),(R u84 Z968 84),(R u84 Z968 84)⟩,(R u104 Z1962 104),(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z218,Z6062,Z218,Z218⟩,⟨(R Z1199 u88 88),(R Z7481 u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2304 45),Z3488⟩,⟨⟨Z508,Z6278,Z508,Z508⟩,Z1413,(R u49 Z2529 49),Z3793⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6512,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1553,Z2784,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5692 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z6945 u64 64) u80 80),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,(R u104 (R u100 Z2073 100) 104),Z3183⟩,⟨⟨(R Z295 u72 72),(R Z6110 u80 80),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1292 93),Z7719,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2328 109),Z3545⟩,⟨⟨Z544,Z6350,Z544,Z544⟩,(R u84 Z1450 84),(R u49 Z2577 49),Z3874⟩,⟨⟨(R Z720 u80 80),Z6554,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1627,Z2847,(R (R (R (R Z4848 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5966,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1108,(R Z7187 u64 64),Z1108,Z1108⟩,Z2180,Z3317⟩,⟨⟨(R Z352 u103 103),Z6162,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1349,(R Z7848 u64 64),Z1349,Z1349⟩,(R u109 Z2362 109),Z3617⟩,⟨⟨Z563,Z6412,Z563,Z563⟩,(R u93 Z1489 93),(R u113 Z2616 113),(R (R Z4746 u8 8) u72 72)⟩,⟨⟨Z780,Z6596,Z780,Z780⟩,(R Z1737 u33 33),(R u113 Z2934 113),(R (R (R (R Z4900 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨Z139,Z6014,Z139,Z139⟩,⟨Z1153,(R Z7409 u80 80),Z1153,Z1153⟩,Z2231,Z3366⟩,⟨⟨Z486,Z6218,Z486,Z486⟩,Z1383,(R u104 Z2475 104),Z3679⟩,⟨⟨(R u44 Z581 44),(R Z6454 u88 88),(R u44 Z581 44),(R u44 Z581 44)⟩,(R u29 Z1505 29),Z2734,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6681,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,(R u104 (R u100 Z1856 100) 104),Z2999,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5479,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,(R Z6782 u80 80),Z979,Z979⟩,Z1975,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u65 Z239 65),Z6080,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1210,(R (R Z7488 u64 64) u80 80),Z1210,Z1210⟩,(R u109 Z2315 109),Z3496⟩,⟨⟨Z512,(R Z6294 u80 80),Z512,Z512⟩,(R u60 Z1420 60),(R u113 Z2549 113),Z3800⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6520,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u29 Z1564 29),(R u39 Z2797 39),(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5737 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z7029,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,(R u109 Z2110 109),Z3207⟩,⟨⟨(R Z299 u72 72),(R Z6122 u88 88),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1315,Z7724,Z1315,Z1315⟩,(R u45 Z2334 45),Z3564⟩,⟨⟨Z548,Z6366,Z548,Z548⟩,(R Z1462 u124 124),(R u49 Z2588 49),Z3878⟩,⟨⟨Z729,Z6562,Z729,Z729⟩,(R Z1631 u64 64),Z2867,(R (R Z4855 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5980,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1119,Z7224,Z1119,Z1119⟩,(R Z2185 u108 108),Z3325⟩,⟨⟨(R u65 Z440 65),(R Z6176 u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1356,Z2382,Z3632⟩,⟨⟨Z567,Z6428,Z567,Z567⟩,(R u93 Z1493 93),(R (R Z2651 u20 20) u36 36),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z787,Z6656,Z787,Z787⟩,Z1756,(R u60 Z2958 60),Z4980⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z6024,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1160,(R (R Z7432 u80 80) u88 88),Z1160,Z1160⟩,(R Z2238 u108 108),Z3408⟩,⟨⟨Z496,Z6238,Z496,Z496⟩,Z1394,(R u113 Z2506 113),Z3733⟩,⟨⟨(R u44 Z585 44),(R Z6472 u88 88),(R u44 Z585 44),(R u44 Z585 44)⟩,(R u29 Z1509 29),Z2750,(R (R Z4775 u8 8) u72 72)⟩,⟨⟨(R u84 Z920 84),(R Z6688 u64 64),(R u84 Z920 84),(R u84 Z920 84)⟩,(R u45 (R u39 Z1873 39) 45),(R (R Z3046 u124 124) u127 127),Z5230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5587,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1018 84),Z6835,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u39 Z1995 39),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z267,Z6090,Z267,Z267⟩,⟨(R (R Z1227 u8 8) u20 20),Z7559,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,(R u109 Z2319 109),Z3527⟩,⟨⟨Z528,(R Z6316 u80 80),Z528,Z528⟩,(R u60 Z1429 60),(R u113 Z2553 113),Z3829⟩,⟨⟨Z682,(R Z6530 u64 64),Z682,Z682⟩,(R u93 Z1581 93),(R (R Z2834 u103 103) u127 127),(R (R (R (R Z4825 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5907 u88 88),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z7125,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2128 109),Z3305⟩,⟨⟨(R Z321 u8 8),Z6134,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1327,Z7761,Z1327,Z1327⟩,(R u45 Z2338 45),Z3578⟩,⟨⟨Z555,Z6386,Z555,Z555⟩,(R u29 Z1474 29),(R u113 Z2602 113),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z750,Z6580,Z750,Z750⟩,(R (R Z1656 u80 80) u88 88),(R u104 Z2874 104),(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5990,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),(R Z7291 u64 64),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2189,Z3337⟩,⟨⟨Z455,(R Z6186 u88 88),Z455,Z455⟩,Z1360,(R u45 Z2395 45),Z3641⟩,⟨⟨(R u44 Z572 44),Z6436,(R u44 Z572 44),(R u44 Z572 44)⟩,(R u93 Z1497 93),(R u100 (R u84 Z2673 84) 100),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z796,Z6664,Z796,Z796⟩,(R u100 Z1799 100),Z2978,(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z6034,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1187,(R (R Z7443 u64 64) u80 80),Z1187,Z1187⟩,(R u60 (R u44 Z2245 44) 60),Z3452⟩,⟨⟨Z500,Z6252,Z500,Z500⟩,Z1403,(R u113 Z2512 113),Z3756⟩,⟨⟨Z605,(R Z6484 u88 88),Z605,Z605⟩,(R u93 Z1529 93),Z2769,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z926,Z6695,Z926,Z926⟩,(R (R Z1920 u97 97) u103 103),(R (R Z3050 u124 124) u127 127),Z5283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5424,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z6748,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R Z1948 u40 40),(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z6052,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z1196 u88 88),(R Z7475 u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u60 (R u44 Z2261 44) 60),Z3464⟩,⟨⟨Z505,Z6270,Z505,Z505⟩,Z1410,(R u49 Z2525 49),Z3764⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6498,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u93 Z1534 93),Z2781,(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5649 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1029 84),Z6878,(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u104 (R u100 Z2067 100) 104),(R Z3180 u64 64)⟩,⟨⟨Z282,Z6102,Z282,Z282⟩,⟨(R u93 Z1281 93),(R (R Z7681 u64 64) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2324 109),Z3536⟩,⟨⟨Z541,(R Z6334 u80 80),Z541,Z541⟩,(R u84 Z1444 84),(R u113 Z2558 113),Z3866⟩,⟨⟨Z715,Z6548,Z715,Z715⟩,(R Z1604 u127 127),(R (R Z2839 u103 103) u127 127),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5958,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,Z7170,Z1096,Z1096⟩,Z2156,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6154,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1345,Z7843,Z1345,Z1345⟩,(R u109 Z2359 109),Z3613⟩,⟨⟨Z560,(R Z6404 u88 88),Z560,Z560⟩,(R u93 Z1486 93),(R u113 Z2613 113),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R Z774 u80 80),Z6590,(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R Z1734 u33 33) u36 36),(R u113 Z2927 113),(R (R (R (R Z4893 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6008,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),Z7351,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2204,Z3357⟩,⟨⟨Z475,Z6210,Z475,Z475⟩,Z1377,Z2435,Z3672⟩,⟨⟨(R u44 Z578 44),(R Z6446 u64 64),(R u44 Z578 44),(R u44 Z578 44)⟩,(R u29 Z1502 29),(R u113 Z2720 113),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z900,Z6676,Z900,Z900⟩,(R u100 Z1848 100),(R Z2995 u124 124),Z5093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5445,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z969 84),(R Z6764 u80 80),(R u84 Z969 84),(R u84 Z969 84)⟩,(R u104 Z1963 104),(R u60 Z3067 60)⟩,⟨⟨(R u65 Z221 65),Z6066,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,(R Z7483 u80 80),Z1200,Z1200⟩,(R u45 Z2312 45),Z3489⟩,⟨⟨Z509,Z6280,Z509,Z509⟩,Z1414,(R u49 Z2530 49),Z3794⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6514,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u29 Z1554 29),Z2785,(R (R (R (R Z4812 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5704 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z6948,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,(R u104 (R (R Z2080 u72 72) u103 103) 104),Z3195⟩,⟨⟨(R Z296 u72 72),Z6114,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),Z7720,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2331 45),Z3546⟩,⟨⟨Z545,(R Z6354 u88 88),Z545,Z545⟩,Z1451,(R u49 Z2578 49),Z3875⟩,⟨⟨(R Z721 u80 80),Z6556,(R Z721 u80 80),(R Z721 u80 80)⟩,(R Z1628 u64 64),Z2853,(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5970 u80 80),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1111,(R Z7191 u80 80),Z1111,Z1111⟩,Z2182,Z3318⟩,⟨⟨Z406,Z6164,Z406,Z406⟩,⟨Z1353,Z7849,Z1353,Z1353⟩,(R u109 Z2363 109),Z3618⟩,⟨⟨Z564,Z6414,Z564,Z564⟩,(R u93 Z1490 93),(R u113 Z2617 113),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z781,(R Z6598 u64 64),Z781,Z781⟩,(R u100 Z1749 100),(R u113 Z2939 113),(R (R (R (R Z4903 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨Z141,Z6018,Z141,Z141⟩,⟨Z1154,(R (R Z7410 u64 64) u80 80),Z1154,Z1154⟩,Z2235,Z3373⟩,⟨⟨Z488,Z6222,Z488,Z488⟩,Z1390,(R (R Z2484 u80 80) u108 108),Z3680⟩,⟨⟨Z582,(R Z6458 u88 88),Z582,Z582⟩,(R u29 Z1506 29),Z2743,(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6682,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,(R u104 (R u100 Z1857 100) 104),(R u60 Z3009 60),(R (R Z5177 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5493 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R Z6789 u80 80),Z980,Z980⟩,(R u39 Z1989 39),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z244,Z6082,Z244,Z244⟩,⟨Z1216,(R Z7501 u88 88),Z1216,Z1216⟩,(R u109 Z2316 109),Z3498⟩,⟨⟨Z518,(R Z6300 u80 80),Z518,Z518⟩,(R u60 Z1423 60),(R u113 Z2550 113),Z3811⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6522,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u29 Z1565 29),(R u39 Z2806 39),(R (R Z4821 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5752 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z7080 u80 80),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,(R u109 Z2115 109),Z3208⟩,⟨⟨Z300,Z6126,Z300,Z300⟩,⟨Z1321,Z7725,Z1321,Z1321⟩,(R u45 Z2335 45),Z3566⟩,⟨⟨Z550,Z6368,Z550,Z550⟩,(R u29 Z1468 29),(R u49 Z2589 49),Z3879⟩,⟨⟨Z745,Z6564,Z745,Z745⟩,(R Z1632 u64 64),Z2868,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5982 u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1120,(R Z7247 u64 64),Z1120,Z1120⟩,(R Z2186 u108 108),Z3328⟩,⟨⟨(R u65 Z441 65),Z6178,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1357,(R u45 (R u39 Z2384 39) 45),Z3633⟩,⟨⟨Z568,Z6430,Z568,Z568⟩,(R u93 Z1494 93),(R u100 (R u84 Z2664 84) 100),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z789,Z6658,Z789,Z789⟩,(R Z1763 u97 97),(R u60 Z2959 60),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z6026 u64 64),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1165,(R (R (R Z7433 u64 64) u80 80) u88 88),Z1165,Z1165⟩,(R Z2239 u108 108),Z3410⟩,⟨⟨Z497,Z6242,Z497,Z497⟩,Z1395,(R u113 Z2507 113),Z3738⟩,⟨⟨Z593,(R Z6474 u88 88),Z593,Z593⟩,(R u29 Z1510 29),Z2754,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u84 Z921 84),Z6690,(R u84 Z921 84),(R u84 Z921 84)⟩,(R u45 (R u39 Z1886 39) 45),(R (R Z3047 u124 124) u127 127),(R (R Z5234 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5601,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1019 84),(R Z6838 u64 64),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u39 Z1996 39),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z268 u8 8),Z6092,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1254,Z7599,Z1254,Z1254⟩,(R u109 Z2320 109),Z3528⟩,⟨⟨Z530,(R Z6326 u80 80),Z530,Z530⟩,(R u60 Z1432 60),(R u113 Z2554 113),Z3830⟩,⟨⟨Z685,(R Z6532 u64 64),Z685,Z685⟩,(R u93 Z1582 93),(R Z2835 u127 127),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5915,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),Z7126,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z2133 u97 97),Z3306⟩,⟨⟨Z340,Z6136,Z340,Z340⟩,⟨Z1329,Z7787,Z1329,Z1329⟩,(R u45 Z2339 45),Z3589⟩,⟨⟨Z556,Z6390,Z556,Z556⟩,(R u29 Z1477 29),(R u113 Z2603 113),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z767,Z6582,Z767,Z767⟩,(R (R Z1657 u80 80) u88 88),(R u104 Z2878 104),(R (R (R (R Z4875 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5992,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),(R Z7296 u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u44 Z2191 44),Z3339⟩,⟨⟨Z459,Z6190,Z459,Z459⟩,Z1362,(R u45 (R u39 Z2397 39) 45),Z3642⟩,⟨⟨Z573,Z6438,Z573,Z573⟩,(R u93 Z1498 93),(R u49 Z2682 49),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R Z798 u8 8),Z6666,(R Z798 u8 8),(R Z798 u8 8)⟩,(R u100 Z1800 100),Z2989,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z6038,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1191,(R Z7451 u80 80),Z1191,Z1191⟩,(R u60 (R u44 Z2248 44) 60),Z3455⟩,⟨⟨Z501,Z6254,Z501,Z501⟩,Z1406,(R u113 Z2515 113),Z3758⟩,⟨⟨(R Z612 u80 80),(R Z6486 u88 88),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u93 Z1530 93),Z2773,(R (R (R (R Z4783 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R Z934 u81 81),Z6696,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1924,(R Z3051 u127 127),(R (R Z5284 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5434,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R Z6749 u80 80),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R u104 Z1954 104),(R u60 Z3061 60)⟩,⟨⟨Z194,(R Z6054 u88 88),Z194,Z194⟩,⟨(R Z1197 u88 88),(R Z7477 u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2299 45),Z3465⟩,⟨⟨Z506,Z6272,Z506,Z506⟩,Z1411,(R u49 Z2526 49),Z3765⟩,⟨⟨Z618,Z6500,Z618,Z618⟩,(R u93 Z1535 93),Z2782,(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5652 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1030 84),Z6879,(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R u104 (R u100 Z2068 100) 104),(R Z3181 u64 64)⟩,⟨⟨Z290,Z6106,Z290,Z290⟩,⟨(R u93 Z1286 93),Z7703,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2325 109),Z3540⟩,⟨⟨Z542,(R Z6341 u80 80),Z542,Z542⟩,Z1445,Z2575,Z3868⟩,⟨⟨(R Z718 u80 80),Z6550,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1606,Z2840,(R (R (R (R Z4837 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5962,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1106,(R Z7173 u80 80),Z1106,Z1106⟩,Z2171,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z6156,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1347,Z7844,Z1347,Z1347⟩,(R u109 Z2360 109),Z3614⟩,⟨⟨Z561,Z6408,Z561,Z561⟩,(R u93 Z1487 93),(R u113 Z2614 113),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z776,Z6592,Z776,Z776⟩,(R (R Z1735 u33 33) u36 36),(R u113 Z2928 113),(R (R (R (R Z4897 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6010,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R Z7352 u64 64),Z1148,Z1148⟩,Z2209,Z3359⟩,⟨⟨Z478,Z6212,Z478,Z478⟩,Z1380,(R (R Z2459 u40 40) u64 64),Z3675⟩,⟨⟨Z579,(R Z6450 u88 88),Z579,Z579⟩,(R u29 Z1503 29),(R u113 Z2726 113),(R (R (R (R Z4767 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z901,Z6678,Z901,Z901⟩,(R u104 (R u100 Z1850 100) 104),(R Z2996 u124 124),Z5141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5453 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z970 84),Z6768,(R u84 Z970 84),(R u84 Z970 84)⟩,(R u104 Z1966 104),(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R u65 Z227 65),Z6068,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1203,(R Z7484 u80 80),Z1203,Z1203⟩,(R u109 Z2313 109),Z3491⟩,⟨⟨Z510,Z6282,Z510,Z510⟩,(R u60 Z1417 60),(R u49 Z2531 49),Z3795⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6516,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R u29 Z1555 29),Z2786,(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5724 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z6971 u88 88),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,(R u45 Z2084 45),Z3197⟩,⟨⟨(R Z297 u72 72),Z6118,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1304 u81 81),Z7721,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u45 Z2332 45),Z3547⟩,⟨⟨Z546,Z6358,Z546,Z546⟩,(R u84 Z1453 84),(R u49 Z2579 49),Z3876⟩,⟨⟨Z722,Z6558,Z722,Z722⟩,(R Z1629 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5974,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,(R Z7200 u80 80),Z1114,Z1114⟩,(R Z2183 u108 108),Z3319⟩,⟨⟨Z429,(R Z6166 u64 64),Z429,Z429⟩,⟨Z1354,(R Z7852 u64 64),Z1354,Z1354⟩,(R u109 Z2364 109),Z3619⟩,⟨⟨Z565,Z6416,Z565,Z565⟩,(R u93 Z1491 93),Z2626,(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z783,(R Z6600 u64 64),Z783,Z783⟩,(R u100 Z1753 100),Z2942,Z4910⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z6020,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1155,(R Z7421 u80 80),Z1155,Z1155⟩,(R Z2236 u108 108),Z3375⟩,⟨⟨Z489,Z6224,Z489,Z489⟩,Z1391,(R u49 Z2490 49),Z3684⟩,⟨⟨(R u44 Z583 44),(R Z6460 u88 88),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u29 Z1507 29),Z2748,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6683,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R u104 (R u100 Z1863 100) 104),Z3041,(R (R Z5192 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5541 u63 63) u127 127),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z988 u81 81),(R Z6791 u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u39 Z1990 39),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z247,Z6086,Z247,Z247⟩,⟨(R (R Z1222 u8 8) u20 20),Z7517,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,(R u109 Z2317 109),Z3500⟩,⟨⟨Z519,(R (R Z6302 u80 80) u88 88),Z519,Z519⟩,Z1425,(R u113 Z2551 113),Z3813⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6524,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u29 Z1567 29),Z2817,(R (R Z4822 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5801 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),(R (R Z7081 u64 64) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2121 109),Z3209⟩,⟨⟨(R u39 Z316 39),Z6130,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1322,Z7728,Z1322,Z1322⟩,(R u45 Z2336 45),Z3572⟩,⟨⟨Z551,Z6378,Z551,Z551⟩,(R u29 Z1470 29),(R u49 Z2590 49),Z3881⟩,⟨⟨Z747,(R Z6566 u64 64),Z747,Z747⟩,(R (R Z1653 u80 80) u88 88),(R u104 Z2869 104),(R (R (R (R Z4858 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5986,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1138,Z7262,Z1138,Z1138⟩,Z2187,Z3333⟩,⟨⟨(R u65 Z446 65),Z6182,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1358,(R u45 Z2386 45),Z3635⟩,⟨⟨(R u44 Z569 44),Z6432,(R u44 Z569 44),(R u44 Z569 44)⟩,(R u93 Z1495 93),(R u84 Z2667 84),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z790,Z6660,Z790,Z790⟩,Z1765,(R u60 Z2962 60),Z4991⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),(R Z6028 u64 64),(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨Z1167,(R Z7440 u80 80),Z1167,Z1167⟩,(R Z2240 u108 108),Z3413⟩,⟨⟨Z498,Z6244,Z498,Z498⟩,Z1396,(R u113 Z2508 113),Z3739⟩,⟨⟨Z594,(R Z6478 u88 88),Z594,Z594⟩,(R u93 Z1527 93),Z2757,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R u84 Z922 84),Z6692,(R u84 Z922 84),(R u84 Z922 84)⟩,(R u109 Z1906 109),(R (R Z3048 u124 124) u127 127),(R (R Z5257 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5606,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1023 84),Z6870,(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R (R u39 Z1998 39) u40 40),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z269 u8 8),Z6094,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1255 29),Z7625,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2321 109),Z3530⟩,⟨⟨Z531,(R Z6328 u80 80),Z531,Z531⟩,Z1440,(R u113 Z2555 113),Z3854⟩,⟨⟨Z694,Z6534,Z694,Z694⟩,(R u93 Z1590 93),(R Z2836 u103 103),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5935,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),Z7165,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2136,Z3310⟩,⟨⟨Z343,Z6146,Z343,Z343⟩,⟨Z1330,Z7789,Z1330,Z1330⟩,(R u109 Z2356 109),Z3591⟩,⟨⟨Z557,Z6394,Z557,Z557⟩,(R u29 Z1483 29),(R u113 Z2604 113),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R Z771 u80 80),Z6584,(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1658 u80 80) u88 88),(R u104 Z2880 104),(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5994,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),(R Z7305 u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u44 Z2197 44),Z3351⟩,⟨⟨Z460,Z6194,Z460,Z460⟩,Z1368,(R u109 Z2409 109),Z3644⟩,⟨⟨(R u44 Z574 44),Z6440,(R u44 Z574 44),(R u44 Z574 44)⟩,(R u93 Z1499 93),(R u113 Z2708 113),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),Z6668,(R Z799 u8 8),(R Z799 u8 8)⟩,(R (R Z1817 u97 97) u103 103),Z2991,Z5066⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),(R Z6042 u80 80),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1192,(R (R Z7452 u64 64) u80 80),Z1192,Z1192⟩,(R u60 (R u44 Z2252 44) 60),Z3456⟩,⟨⟨Z502,Z6256,Z502,Z502⟩,Z1407,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3759⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z6490 u64 64) u88 88),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u93 Z1531 93),Z2775,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z936,(R Z6698 u64 64),Z936,Z936⟩,Z1931,(R u60 Z3054 60),(R (R Z5297 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5439,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z967 84),Z6753,(R u84 Z967 84),(R u84 Z967 84)⟩,(R u104 Z1961 104),(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R u1 Z195 1),Z6058,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),(R (R Z7478 u64 64) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2303 45),Z3471⟩,⟨⟨Z507,Z6274,Z507,Z507⟩,Z1412,(R u49 Z2528 49),Z3773⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6510,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1536 93),Z2783,(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5662 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1031 84),(R Z6944 u80 80),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u104 Z2070 104),(R Z3182 u64 64)⟩,⟨⟨Z293,Z6108,Z293,Z293⟩,⟨(R u93 Z1287 93),Z7718,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2326 109),Z3542⟩,⟨⟨Z543,(R Z6343 u80 80),Z543,Z543⟩,(R u84 Z1447 84),(R u49 Z2576 49),Z3873⟩,⟨⟨(R Z719 u80 80),Z6552,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1623,Z2844,(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5964,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,Z7177,Z1107,Z1107⟩,Z2172,(R Z3316 u124 124)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z6158,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1348,Z7846,Z1348,Z1348⟩,(R u109 Z2361 109),Z3615⟩,⟨⟨Z562,Z6410,Z562,Z562⟩,(R u93 Z1488 93),(R u113 Z2615 113),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z778,Z6594,Z778,Z778⟩,(R (R Z1736 u33 33) u36 36),(R u113 Z2933 113),(R (R Z4899 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6012,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1149,Z7390,Z1149,Z1149⟩,Z2230,Z3363⟩,⟨⟨Z481,Z6214,Z481,Z481⟩,Z1381,(R u104 Z2469 104),Z3677⟩,⟨⟨(R u44 Z580 44),(R Z6452 u88 88),(R u44 Z580 44),(R u44 Z580 44)⟩,(R u29 Z1504 29),Z2731,(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6680,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,(R u104 (R u100 Z1851 100) 104),(R Z2998 u124 124),(R (R Z5147 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5474,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z972 84),(R Z6778 u64 64),(R u84 Z972 84),(R u84 Z972 84)⟩,Z1969,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R u65 Z233 65),Z6078,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1205,(R Z7486 u80 80),Z1205,Z1205⟩,(R u109 Z2314 109),Z3495⟩,⟨⟨Z511,Z6288,Z511,Z511⟩,Z1419,(R u49 Z2532 49),Z3799⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6518,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u29 Z1556 29),Z2787,(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5736,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1039 84),Z6987,(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u45 Z2090 45),Z3198⟩,⟨⟨Z298,Z6120,Z298,Z298⟩,⟨Z1307,Z7723,Z1307,Z1307⟩,(R u45 Z2333 45),Z3550⟩,⟨⟨Z547,Z6362,Z547,Z547⟩,(R u84 Z1456 84),(R u49 Z2587 49),Z3877⟩,⟨⟨Z724,Z6560,Z724,Z724⟩,(R Z1630 u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z4854 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5978,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1116,(R (R Z7201 u64 64) u80 80),Z1116,Z1116⟩,(R Z2184 u108 108),Z3320⟩,⟨⟨(R u65 Z434 65),Z6170,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1355,(R u109 Z2365 109),Z3620⟩,⟨⟨Z566,Z6426,Z566,Z566⟩,(R u93 Z1492 93),Z2628,(R (R (R (R Z4750 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z784,Z6654,Z784,Z784⟩,(R u100 Z1754 100),Z2946,Z4979⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z6022,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1158,(R (R Z7422 u64 64) u80 80),Z1158,Z1158⟩,(R Z2237 u108 108),Z3382⟩,⟨⟨Z492,Z6228,Z492,Z492⟩,Z1393,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3686⟩,⟨⟨(R u44 Z584 44),(R Z6470 u88 88),(R u44 Z584 44),(R u44 Z584 44)⟩,(R u29 Z1508 29),Z2749,(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R Z908 u17 17),Z6684,(R Z908 u17 17),(R Z908 u17 17)⟩,(R (R u100 Z1868 100) u108 108),Z3045,(R (R Z5221 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5571 u63 63) u127 127),Z35,Z35⟩,⟨(R u84 Z1017 84),(R (R Z6792 u64 64) u80 80),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u39 Z1994 39),(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z256,Z6088,Z256,Z256⟩,⟨(R (R Z1224 u8 8) u20 20),Z7557,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,(R u109 Z2318 109),Z3505⟩,⟨⟨Z522,(R Z6306 u80 80),Z522,Z522⟩,(R u60 Z1426 60),(R u113 Z2552 113),Z3826⟩,⟨⟨Z671,Z6528,Z671,Z671⟩,(R u93 Z1580 93),Z2820,(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5849 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),Z7124,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2122 109),Z3304⟩,⟨⟨(R u39 Z320 39),Z6132,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1323,Z7730,Z1323,Z1323⟩,(R u45 Z2337 45),Z3574⟩,⟨⟨Z554,Z6382,Z554,Z554⟩,(R u29 Z1473 29),(R u49 Z2591 49),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z748,Z6578,Z748,Z748⟩,(R Z1655 u80 80),(R u104 Z2872 104),(R (R Z4872 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5988,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z7285,Z1140,Z1140⟩,(R Z2188 u108 108),Z3335⟩,⟨⟨(R u65 Z447 65),Z6184,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1359,(R u45 (R u39 Z2393 39) 45),Z3639⟩,⟨⟨Z570,Z6434,Z570,Z570⟩,(R u93 Z1496 93),(R u100 (R u84 Z2670 84) 100),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z793,Z6662,Z793,Z793⟩,(R (R Z1789 u33 33) u36 36),Z2965,Z5005⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z6030,(R (R (R Z167 u8 8) u20 20) u36 36),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨Z1172,(R Z7442 u80 80),Z1172,Z1172⟩,Z2241,Z3422⟩,⟨⟨Z499,(R Z6246 u88 88),Z499,Z499⟩,Z1400,(R u113 Z2511 113),Z3741⟩,⟨⟨Z599,(R Z6482 u88 88),Z599,Z599⟩,(R u93 Z1528 93),Z2764,(R (R Z4779 u8 8) u72 72)⟩,⟨⟨(R u84 Z923 84),Z6694,(R u84 Z923 84),(R u84 Z923 84)⟩,(R u109 Z1917 109),(R Z3049 u124 124),(R (R Z5267 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5607 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1024 84),Z6874,(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R (R u39 Z1999 39) u40 40),Z3158⟩,⟨⟨(R Z270 u8 8),Z6096,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1260 29),(R Z7638 u88 88),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u109 Z2322 109),Z3531⟩,⟨⟨Z534,(R Z6330 u80 80),Z534,Z534⟩,(R u84 Z1441 84),(R u113 Z2556 113),Z3860⟩,⟨⟨Z695,Z6536,Z695,Z695⟩,(R u93 Z1591 93),(R (R Z2837 u103 103) u127 127),(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨Z87,Z5939,Z87,Z87⟩,⟨(R u93 Z1088 93),Z7167,(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u44 Z2150 44),(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R Z347 u72 72),Z6148,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1336,Z7835,Z1336,Z1336⟩,(R u109 Z2357 109),Z3594⟩,⟨⟨Z558,(R Z6398 u64 64),Z558,Z558⟩,(R u93 Z1484 93),(R u113 Z2605 113),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R Z772 u80 80),Z6586,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1712,Z2893,(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5996,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1145 u88 88),(R (R Z7306 u64 64) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u44 Z2198 44),Z3352⟩,⟨⟨Z471,Z6196,Z471,Z471⟩,Z1369,(R u109 Z2412 109),Z3649⟩,⟨⟨(R u44 Z575 44),Z6442,(R u44 Z575 44),(R u44 Z575 44)⟩,Z1500,(R u113 Z2713 113),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R Z802 u8 8),(R Z6670 u64 64),(R Z802 u8 8),(R Z802 u8 8)⟩,(R u104 (R u100 Z1845 100) 104),(R Z2993 u124 124),(R (R Z5072 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z6046,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1193,(R Z7459 u80 80),Z1193,Z1193⟩,(R u60 (R u44 Z2254 44) 60),Z3458⟩,⟨⟨Z503,Z6258,Z503,Z503⟩,Z1408,(R u49 Z2523 49),Z3762⟩,⟨⟨(R Z615 u108 108),Z6494,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u93 Z1532 93),Z2778,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R Z6706 u64 64),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,Z1943,(R u60 (R u44 Z3055 44) 60),(R (R Z5312 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20440 ok20440)
